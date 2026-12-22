import Anderson3D.GapALegalRowSweep
import Anderson3D.GapAReset2Core

/-!
# Part A, O3: the per-row decompositions at the stage states, and the bounds they give

`RowSweep.Ends Sw st_in st_sw κ`: the first state of the sweep is the entering stage state (mass
one), the last one is the post-sweep stage state, whose clock is `κ t` (`κ = q`).

* `fourth_hrow`, `spatial_hrow`, `lag_hrow`: the hypotheses `hrow` of `fourth_pre_of_accumulation`,
  `spatial_pre_of_accumulation`, `lag_of_accumulation`. The increase `δ k` of a tile runs from the
  state BEFORE its preconversion, so it is the outer allowance of the record plus the preconversion
  error of that tile (`O(t)` for `U` and `S`); `δ_conv = 0` there.
* `hH_in`, `hsp_pre`, `hGdiag`: the fields of `GapAReset2.PreResetCore` with these names.
* `prefixSweep`, `defect_colour`, `defect_colour_pow`: the weighted defect at every prefix, colour by
  colour. The entering value is zero: that is the input `exact_reset` of the entering boundary.
* `lag_pow`, `bPlus_pow`: the size of the pre-reset lag, in sup norm and in the norm `B₊`, with the
  exponents `lagExp`, `bPlusExp`.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Exponent of the pre-reset lag in sup norm. -/
def lagExp : ℝ := Freedman.sPar

/-- Exponent of the weighted defect after all colours. -/
def defectEndExp (P : ScaleParams) : ℝ := colorDefectExp P P.Nc

/-- Exponent of the pre-reset lag in the norm `B₊`. -/
def bPlusExp (P : ScaleParams) : ℝ := defectEndExp P / 2

namespace MassState

lemma S2_nonneg {M : MassState L} (ht : 0 ≤ M.t) (i : Torus3D L) : 0 ≤ M.S2 i :=
  Finset.sum_nonneg fun j _ => by split_ifs <;> positivity

lemma S2_eq_zero {M : MassState L} (h : ∀ i ∈ M.act, M.U i = 0) (i : Torus3D L) : M.S2 i = 0 :=
  Finset.sum_eq_zero fun j hj => by rw [h j hj]; simp

end MassState

namespace RowSweep

variable {K : RowConst} (Sw : RowSweep K L)

/-- The sweep starts at `st_in` and ends at `st_sw`, whose clock is `κ` times the entering one. -/
structure Ends (st_in st_sw : GlobalStageState L) (κ : ℝ) : Prop where
  entry : MassState.Matches (Sw.M 0) st_in
  exit : MassState.Matches (Sw.M Sw.n) st_sw
  t_in : st_in.t = K.t
  t_sw : st_sw.t = κ * K.t
  κ_nn : 0 ≤ κ
  κ_le : κ ≤ 1

variable {Sw} {st_in st_sw : GlobalStageState L} {κ : ℝ}

namespace Ends

variable (h : Sw.Ends st_in st_sw κ)
include h

lemma act_out : (Sw.M Sw.n).act = st_sw.activeSet := h.exit.act_eq
lemma act_in {i : Torus3D L} (hi : i ∈ st_sw.activeSet) : i ∈ st_in.activeSet := by
  rw [← h.act_out] at hi; rw [← h.entry.act_eq]; exact Sw.act_anti (Nat.zero_le _) le_rfl hi
lemma t_sw_nn : 0 ≤ st_sw.t := by rw [h.t_sw]; exact mul_nonneg h.κ_nn K.ht.le

/-- **`hrow` of `fourth_pre_of_accumulation`.** -/
theorem fourth_hrow (i : {i // i ∈ st_sw.activeSet}) :
    st_sw.activeRowFourthSum i ≤ st_in.activeRowFourthSum ⟨i.1, h.act_in i.2⟩ +
      (∑ k ∈ Sw.near i.1, Sw.δH k) + 0 + K.KH * Sw.tau := by
  have hi : i.1 ∈ (Sw.M Sw.n).act := by rw [h.act_out]; exact i.2
  have h1 := Sw.fourth_row hi
  have h2 := h.exit.fourth_eq h.t_sw_nn (κ := κ) (by rw [Sw.t_all le_rfl]; exact h.t_sw) i
  have h3 := h.entry.fourth_eq (by rw [h.t_in]; exact K.ht.le) (κ := 1)
    (by rw [Sw.t_eq, h.t_in, one_mul]) ⟨i.1, h.act_in i.2⟩
  have h4 : κ ^ 2 * (Sw.M Sw.n).H4 i.1 ≤ 1 * (Sw.M Sw.n).H4 i.1 :=
    mul_le_mul_of_nonneg_right (pow_le_one₀ h.κ_nn h.κ_le) (MassState.H4_nonneg _ _)
  rw [h2, h3]; linarith

/-- **`hrow` of `spatial_pre_of_accumulation`**, from the entering spatial decay. -/
theorem spatial_hrow {C_in : ℝ}
    (hin : ∀ i ∈ st_in.activeSet, ∀ j ∈ st_in.activeSet, i ≠ j → st_in.activeOffDiagWnorm i j ≤
      C_in * (1 + (ResetGeom.torusLinfDist L i j : ℝ)) ^ (-Freedman.betaPar)) :
    ∀ i ∈ st_sw.activeSet, ∀ j ∈ st_sw.activeSet, i ≠ j →
      (1 + (ResetGeom.torusLinfDist L i j : ℝ)) ^ Freedman.betaPar * st_sw.activeOffDiagWnorm i j ≤
        C_in + (∑ k ∈ Sw.near2 i j, Sw.δW k) + 0 + 2 * K.KW * Sw.tau := by
  intro i hi j hj hij
  have h1 := Sw.pair_row (i := i) (j := j) (by rw [h.act_out]; exact hi)
    (by rw [h.act_out]; exact hj) hij
  rw [h.exit.W_eq hi hj, h.entry.W_eq (h.act_in hi) (h.act_in hj)] at h1
  have hd : 0 < 1 + (ResetGeom.torusLinfDist L i j : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left (hin i (h.act_in hi) j (h.act_in hj) hij) (wt_nonneg i j)
  have h3 : wt i j * (C_in * (1 + (ResetGeom.torusLinfDist L i j : ℝ)) ^ (-Freedman.betaPar)) =
      C_in := by
    unfold wt
    rw [mul_left_comm, ← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [h3] at h2
  unfold wt at h1 h2
  linarith

/-- **`hrow` of `lag_of_accumulation`**: the lag vanishes at the entering boundary
(`exact_reset`). -/
theorem lag_hrow (hreset : ∀ i ∈ st_in.activeSet, st_in.siteU i = 0) :
    ∀ i ∈ st_sw.activeSet,
      ‖st_sw.siteU i‖ ≤ 0 + (∑ k ∈ Sw.near i, Sw.δU k) + 0 + K.KU * Sw.tau := by
  intro i hi
  have h1 := Sw.lag_row (i := i) (by rw [h.act_out]; exact hi)
  rw [h.exit.U_eq hi, h.entry.U_eq (h.act_in hi), hreset i (h.act_in hi), norm_zero] at h1
  linarith

/-- **`PreResetCore.hH_in`.** -/
theorem hH_in {H_in δ : ℝ} (hδ : 0 ≤ δ) (hH : ∀ i, st_in.activeRowFourthSum i ≤ H_in)
    (hloc : ∀ k < Sw.n, Sw.δH k ≤ δ) (i : {x // x ∈ st_sw.activeSet}) :
    st_sw.activeRowFourthSum i ≤ H_in + Sw.M_ov * δ + 0 + K.KH * Sw.tau :=
  fourth_pre_of_accumulation st_sw (fun i => Sw.near i.1) Sw.δH
    (fun i => st_in.activeRowFourthSum ⟨i.1, h.act_in i.2⟩) hδ (fun i => Sw.near_card i.1)
    (fun _ k hk => hloc k (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)) (fun _ => hH _)
    h.fourth_hrow i

/-- **`PreResetCore.hsp_pre`.** -/
theorem hsp_pre {C_in δ : ℝ} (hδ : 0 ≤ δ)
    (hin : ∀ i ∈ st_in.activeSet, ∀ j ∈ st_in.activeSet, i ≠ j → st_in.activeOffDiagWnorm i j ≤
      C_in * (1 + (ResetGeom.torusLinfDist L i j : ℝ)) ^ (-Freedman.betaPar))
    (hloc : ∀ k < Sw.n, Sw.δW k ≤ δ) :
    ∀ i ∈ st_sw.activeSet, ∀ j ∈ st_sw.activeSet, i ≠ j → st_sw.activeOffDiagWnorm i j ≤
      (C_in + Sw.M_ov * δ + 0 + 2 * K.KW * Sw.tau) *
        (1 + (ResetGeom.torusLinfDist L i j : ℝ)) ^ (-Freedman.betaPar) :=
  spatial_pre_of_accumulation st_sw Sw.near2 Sw.δW hδ Sw.near2_card
    (fun _ _ k hk => hloc k (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)) (h.spatial_hrow hin)

/-- Sup bound of the pre-reset lag. -/
theorem lag_sup {δ : ℝ} (hδ : 0 ≤ δ) (hreset : ∀ i ∈ st_in.activeSet, st_in.siteU i = 0)
    (hloc : ∀ k < Sw.n, Sw.δU k ≤ δ) :
    ∀ i ∈ st_sw.activeSet, ‖st_sw.siteU i‖ ≤ Sw.M_ov * δ + 0 + K.KU * Sw.tau :=
  lag_of_accumulation st_sw Sw.near Sw.δU hδ Sw.near_card
    (fun _ k hk => hloc k (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)) (h.lag_hrow hreset)

/-- **`PreResetCore.hGdiag`** through the lag. -/
theorem hGdiag {δ A_min C_r : ℝ} (hδ : 0 ≤ δ)
    (hreset : ∀ i ∈ st_in.activeSet, st_in.siteU i = 0) (hloc : ∀ k < Sw.n, Sw.δU k ≤ δ)
    (hAmin : 0 < A_min) (hCr : 0 ≤ C_r) (hA : ∀ i ∈ st_sw.activeSet, A_min ≤ ‖st_sw.siteA i‖)
    (hr : ∀ i ∈ st_sw.activeSet, ‖(st_sw.site i).rExact‖ ≤ C_r) :
    ∀ i ∈ st_sw.activeSet, ‖st_sw.fullRes i i‖ ≤
      (Sw.M_ov * δ + 0 + K.KU * Sw.tau + C_r / A_min + C_r) / A_min :=
  hGdiag_of_lag st_sw hAmin hCr hA hr (h.lag_sup hδ hreset hloc)

/-- Weighted defect of the post-sweep state. -/
theorem defect_end {D : ℝ} (hD : ∀ i ∈ (Sw.M Sw.n).act, (Sw.M Sw.n).S2 i ≤ D)
    (i : {x // x ∈ st_sw.activeSet}) : st_sw.activeWeightedDefect i ≤ D := by
  have hi : i.1 ∈ (Sw.M Sw.n).act := by rw [h.act_out]; exact i.2
  have h2 := h.exit.defect_eq h.t_sw_nn (κ := κ) (by rw [Sw.t_all le_rfl]; exact h.t_sw) i
  have h0 : 0 ≤ (Sw.M Sw.n).S2 i.1 :=
    MassState.S2_nonneg (by rw [Sw.t_all le_rfl]; exact K.ht.le) _
  rw [h2]
  exact (mul_le_of_le_one_left h0 h.κ_le).trans (hD i.1 hi)

/-- The diagonal weight `W_ii` of the post-sweep state. -/
lemma Wdiag_le {Λ : ℝ} (hU : ∀ i ∈ st_sw.activeSet, ‖st_sw.siteU i‖ ≤ Λ) {i : Torus3D L}
    (hi : i ∈ st_sw.activeSet) : ‖st_sw.siteWdiag i‖ ≤ Λ + K.C_ρ := by
  have hi' : i ∈ (Sw.M Sw.n).act := by rw [h.act_out]; exact hi
  have hρ := (Sw.coord_all le_rfl i hi').2.1
  unfold GlobalStageState.siteWdiag
  by_cases hc : (st_sw.site i).kind = .coupled
  · rw [ite_eq_left hc]; linarith [hU i hi, K.hCρ]
  · rw [ite_eq_right hc]
    have h1 : st_sw.siteU i = ((st_sw.site i).ℓ : ℂ) * st_sw.fullRes i i - (Sw.M Sw.n).rho i := by
      rw [← h.exit.U_eq hi, MassState.U_eq, h.exit.A_eq hi, h.exit.res_eq]
      simp [GlobalStageState.siteA, hc]
    have h2 : ((st_sw.site i).ℓ : ℂ) * st_sw.fullRes i i =
        st_sw.siteU i + (Sw.M Sw.n).rho i := by rw [h1]; ring
    rw [h2]
    exact (norm_add_le _ _).trans (add_le_add (hU i hi) hρ)

/-- **The lag in the norm `B₊`**: the off-diagonal part is the weighted defect, the diagonal part is
the lag itself. -/
theorem bPlus_le {D Λ : ℝ} (hD0 : 0 ≤ D) (hΛ : 0 ≤ Λ)
    (hD : ∀ i ∈ (Sw.M Sw.n).act, (Sw.M Sw.n).S2 i ≤ D)
    (hU : ∀ i ∈ st_sw.activeSet, ‖st_sw.siteU i‖ ≤ Λ) :
    ResetGeom.ResetParams.weightedBPlus st_sw.activeF st_sw.t
        (fun i : {x // x ∈ st_sw.activeSet} => st_sw.siteU i.1) ≤
      Real.sqrt D + Real.sqrt K.t * ((Λ + K.C_ρ + 1) * Λ) := by
  have ht := h.t_sw_nn
  have htK : st_sw.t ≤ K.t := by rw [h.t_sw]; exact mul_le_of_le_one_left K.ht.le h.κ_le
  have hsq := Real.sqrt_le_sqrt htK
  have hs0 := Real.sqrt_nonneg K.t
  have hCρ := K.hCρ
  have hnorm : ‖(fun i : {x // x ∈ st_sw.activeSet} => st_sw.siteU i.1)‖ ≤ Λ :=
    (pi_norm_le_iff_of_nonneg hΛ).2 fun i => hU i.1 i.2
  have hlast : Real.sqrt st_sw.t * ‖(fun i : {x // x ∈ st_sw.activeSet} => st_sw.siteU i.1)‖ ≤
      Real.sqrt K.t * Λ := mul_le_mul hsq hnorm (norm_nonneg _) hs0
  have hprod : 0 ≤ Real.sqrt K.t * ((Λ + K.C_ρ) * Λ) := by positivity
  rw [ResetGeom.ResetParams.weightedBPlus_le_iff _ _ _ (by
    have := Real.sqrt_nonneg D; nlinarith)]
  intro i
  have hsum : ∑ j, st_sw.activeF i j * ‖st_sw.siteU j.1‖ ^ 2 =
      st_sw.activeWeightedDefect i + st_sw.activeF i i * ‖st_sw.siteU i.1‖ ^ 2 := by
    unfold GlobalStageState.activeWeightedDefect
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 1
    rw [← Finset.sum_erase_add (a := i) (f := fun j => if j = i then (0 : ℝ) else _) _
      (Finset.mem_univ i)]
    simp only [↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  have hFii : st_sw.activeF i i * ‖st_sw.siteU i.1‖ ^ 2 ≤
      (Real.sqrt K.t * ((Λ + K.C_ρ) * Λ)) ^ 2 := by
    have h1 : st_sw.activeF i i = st_sw.t * ‖st_sw.siteWdiag i.1‖ ^ 2 := by
      unfold GlobalStageState.activeF GlobalStageState.activeK
      rw [ite_eq_left rfl, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht]
    rw [h1, mul_pow, Real.sq_sqrt K.ht.le, mul_pow, mul_assoc]
    exact mul_le_mul htK (mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) (h.Wdiag_le hU i.2) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hU i.1 i.2) 2) (by positivity) (by positivity))
      (by positivity) K.ht.le
  have hroot : Real.sqrt (∑ j, st_sw.activeF i j * ‖st_sw.siteU j.1‖ ^ 2) ≤
      Real.sqrt D + Real.sqrt K.t * ((Λ + K.C_ρ) * Λ) := by
    rw [hsum]
    refine Real.sqrt_le_iff.2 ⟨by have := Real.sqrt_nonneg D; positivity, ?_⟩
    have h1 := h.defect_end hD i
    have h2 := Real.sq_sqrt hD0
    have h3 := mul_nonneg (Real.sqrt_nonneg D) hprod
    nlinarith
  linarith

end Ends

/-! ### Prefixes and colours -/

variable (Sw)

/-- The first `m` steps of a sweep. -/
def prefixSweep (m : ℕ) (hm : m ≤ Sw.n) : RowSweep K L :=
  { Sw with
    n := m
    step := fun k hk => Sw.step k (by omega)
    overlap := fun i => (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.range_subset_range.2 hm))).trans (Sw.overlap i)
    sep := fun k hk => Sw.sep k (by omega)
    metric := fun x y => (Sw.metric x y).trans (StageTrans.collapsedDist_mono_subset
      (by have := Sw.hL; omega) (Sw.term_sub hm) x y) }

/-- **Weighted defect before a tile of colour `l`**. `col k` is the
colour of step `k`; tested regions of one colour are disjoint; steps before `m` that test `i` have
colour `< l`. The increase of a tile of colour `l'` is at most `D l'`. -/
theorem defect_colour (col : ℕ → ℕ) (D : ℕ → ℝ) (hD0 : ∀ l, 0 ≤ D l)
    (hdisj : ∀ k < Sw.n, ∀ k' < Sw.n, k ≠ k' → col k = col k' → Disjoint (Sw.Q k) (Sw.Q k'))
    (hD : ∀ k < Sw.n, Sw.δS k ≤ D (col k)) {m : ℕ} (hm : m ≤ Sw.n) {l : ℕ} {i : Torus3D L}
    (hi : i ∈ (Sw.M m).act) (hcol : ∀ k < m, i ∈ Sw.Q k → col k < l) :
    (Sw.M m).S2 i ≤ (Sw.M 0).S2 i + (∑ l' ∈ Finset.range l, D l') + K.KS * Sw.tau := by
  have h1 := (Sw.prefixSweep m hm).defect_row (i := i) hi
  have h2 : ∑ k ∈ (Sw.prefixSweep m hm).near i, Sw.δS k ≤ ∑ l' ∈ Finset.range l, D l' := by
    have hmem : ∀ k ∈ (Sw.prefixSweep m hm).near i, k < m ∧ i ∈ Sw.Q k := fun k hk => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hk; exact ⟨Finset.mem_range.1 a, b⟩
    have hinj : Set.InjOn col ((Sw.prefixSweep m hm).near i) := fun k hk k' hk' he => by
      by_contra hne
      obtain ⟨a, b⟩ := hmem k hk
      obtain ⟨a', b'⟩ := hmem k' hk'
      exact Finset.disjoint_left.1 (hdisj k (by omega) k' (by omega) hne he) b b'
    calc _ ≤ ∑ k ∈ (Sw.prefixSweep m hm).near i, D (col k) :=
          Finset.sum_le_sum fun k hk => hD k (by have := (hmem k hk).1; omega)
      _ = ∑ l' ∈ ((Sw.prefixSweep m hm).near i).image col, D l' := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun l' hl' => by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl'
          exact Finset.mem_range.2 (hcol k (hmem k hk).1 (hmem k hk).2)) fun l' _ _ => hD0 l'
  have h3 : (Sw.prefixSweep m hm).tau = Sw.tau := rfl
  rw [h3] at h1
  exact h1.trans (add_le_add (add_le_add le_rfl h2) le_rfl)

end RowSweep

/-- **The colour budget closes with the outer defect allowance `3/5 t^(r - d)`**: the sum over the
earlier colours stays below `3/4` of the cap of the current colour once `t^d ≤ 1/5`. -/
theorem colour_budget (P : ScaleParams) {t : ℝ} (ht : 0 < t) (hd : t ^ P.d_col ≤ 1 / 5) (l : ℕ) :
    ∑ l' ∈ Finset.range l, (3 / 5 : ℝ) * t ^ colorDefectExp P (l' + 1) ≤
      3 / 4 * t ^ colorDefectExp P l := by
  induction l with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ l ih =>
    rw [Finset.sum_range_succ]
    have h1 : t ^ colorDefectExp P l = t ^ colorDefectExp P (l + 1) * t ^ P.d_col := by
      rw [← Real.rpow_add ht]; congr 1; unfold colorDefectExp; push_cast; ring
    have h2 : 0 < t ^ colorDefectExp P (l + 1) := Real.rpow_pos_of_pos ht _
    have h3 := mul_le_mul_of_nonneg_left hd h2.le
    rw [h1] at ih
    linarith

namespace RowSweep

variable {K : RowConst} (Sw : RowSweep K L)

/-- **Weighted defect before colour `l` is at most `t^(r_l)`**, the entering hypothesis of a tile of
colour `l`. `ε` is the preconversion error of one tile. The entering lag is zero (`exact_reset`). -/
theorem defect_colour_pow (P : ScaleParams) (hd : K.t ^ P.d_col ≤ 1 / 5)
    (hreset : ∀ i ∈ (Sw.M 0).act, (Sw.M 0).U i = 0) (col : ℕ → ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hdisj : ∀ k < Sw.n, ∀ k' < Sw.n, k ≠ k' → col k = col k' → Disjoint (Sw.Q k) (Sw.Q k'))
    (hD : ∀ k < Sw.n, Sw.δS k ≤ 3 / 5 * K.t ^ colorDefectExp P (col k + 1) + ε)
    {m : ℕ} (hm : m ≤ Sw.n) {l : ℕ} {i : Torus3D L} (hi : i ∈ (Sw.M m).act)
    (hcol : ∀ k < m, i ∈ Sw.Q k → col k < l)
    (hsmall : l * ε + K.KS * Sw.tau ≤ 1 / 4 * K.t ^ colorDefectExp P l) :
    (Sw.M m).S2 i ≤ K.t ^ colorDefectExp P l := by
  have h1 := Sw.defect_colour col (fun l' => 3 / 5 * K.t ^ colorDefectExp P (l' + 1) + ε)
    (fun l' => by have := Real.rpow_pos_of_pos K.ht (colorDefectExp P (l' + 1)); positivity)
    hdisj hD hm hi hcol
  rw [MassState.S2_eq_zero hreset, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h1
  have h2 := colour_budget P K.ht hd l
  linarith

variable {Sw} {st_in st_sw : GlobalStageState L} {κ : ℝ}

/-- **Sup norm of the pre-reset lag**: `(2 M_ov + 1) t^lagExp`. `ε` is the preconversion error. -/
theorem Ends.lag_pow (h : Sw.Ends st_in st_sw κ) {ε : ℝ} (hε : 0 ≤ ε)
    (hreset : ∀ i ∈ st_in.activeSet, st_in.siteU i = 0)
    (hloc : ∀ k < Sw.n, Sw.δU k ≤ 2 * K.t ^ Freedman.sPar + ε)
    (hsmall : Sw.M_ov * ε + K.KU * Sw.tau ≤ K.t ^ lagExp) :
    ∀ i ∈ st_sw.activeSet, ‖st_sw.siteU i‖ ≤ (2 * Sw.M_ov + 1) * K.t ^ lagExp := by
  intro i hi
  have := h.lag_sup (add_nonneg (by have := Real.rpow_pos_of_pos K.ht Freedman.sPar; positivity) hε)
    hreset hloc i hi
  unfold lagExp at *
  linarith

/-- **The pre-reset lag in the norm `B₊`**: leading term `t^bPlusExp`, diagonal term
`√t * (constant) * t^lagExp`. -/
theorem Ends.bPlus_pow (h : Sw.Ends st_in st_sw κ) (P : ScaleParams) (hd : K.t ^ P.d_col ≤ 1 / 5)
    (hreset : ∀ i ∈ st_in.activeSet, st_in.siteU i = 0) (col : ℕ → ℕ)
    (hcolN : ∀ k < Sw.n, col k < P.Nc) {ε : ℝ} (hε : 0 ≤ ε)
    (hdisj : ∀ k < Sw.n, ∀ k' < Sw.n, k ≠ k' → col k = col k' → Disjoint (Sw.Q k) (Sw.Q k'))
    (hD : ∀ k < Sw.n, Sw.δS k ≤ 3 / 5 * K.t ^ colorDefectExp P (col k + 1) + ε)
    (hsmall : P.Nc * ε + K.KS * Sw.tau ≤ 1 / 4 * K.t ^ defectEndExp P) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hU : ∀ i ∈ st_sw.activeSet, ‖st_sw.siteU i‖ ≤ Λ) :
    ResetGeom.ResetParams.weightedBPlus st_sw.activeF st_sw.t
        (fun i : {x // x ∈ st_sw.activeSet} => st_sw.siteU i.1) ≤
      K.t ^ bPlusExp P + Real.sqrt K.t * ((Λ + K.C_ρ + 1) * Λ) := by
  have h0 : ∀ i ∈ (Sw.M 0).act, (Sw.M 0).U i = 0 := fun i hi => by
    have hi' : i ∈ st_in.activeSet := by rw [← h.entry.act_eq]; exact hi
    rw [h.entry.U_eq hi']; exact hreset i hi'
  have h1 := h.bPlus_le (D := K.t ^ defectEndExp P) (Real.rpow_pos_of_pos K.ht _).le hΛ
    (fun i hi => Sw.defect_colour_pow P hd h0 col hε hdisj hD le_rfl hi
      (fun k hk _ => hcolN k hk) hsmall) hU
  have h2 : Real.sqrt (K.t ^ defectEndExp P) = K.t ^ bPlusExp P := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul K.ht.le]; congr 1; unfold bPlusExp; ring
  rwa [h2] at h1

end RowSweep

/-- The `B₊` exponent keeps a definite margin above `δ/4`. -/
theorem bPlusExp_lower (P : ScaleParams)
    (hd : (P.Nc : ℝ) * P.d_col ≤ Freedman.etaPar / 8) :
    Freedman.deltaPar / 4 + Freedman.etaPar / 16 ≤ bPlusExp P := by
  unfold bPlusExp defectEndExp colorDefectExp; linarith

end

end Anderson3D.GapALegal
