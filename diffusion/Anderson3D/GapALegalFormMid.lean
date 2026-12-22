import Anderson3D.GapALegalFormSweep
import Anderson3D.GapALegalFormSharp
import Anderson3D.GapALegalRowConv
import Anderson3D.GapCFormSharp

/-!
# Part A, O1: broad and sharp form at the sweep endpoint, with free constants

* `portMass_eq_sq`: at an exactly reset state the port mass `M_i = p_i ∑_j F_ij p_j` equals `p_i²`
  (Ward identity). So the entering terms `hM_lo`, `hM_hi` hold with `ε_M = 0`.
* `p_ratio_of_path`: `hp_out_rel` from the steps of the sweep.
* `mid_forms_of_hX`: `SharpMid` and the broad form of the post-sweep state, with arbitrary entering
  constants `c_b, C_b, C_s` (per-stage constants are allowed).
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open AndersonTools TrialUpdates
open scoped Matrix

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Ward identity on a row, as an equality. -/
theorem ward_row (hL : 3 ≤ L) {M : MassState L} (hU : IsUnit M.op.det) (i : Torus3D L) :
    (M.res i i).im = ∑ j ∈ M.act, M.mass j * M.t * (M.site j).rExact.im * ‖M.res i j‖ ^ 2 := by
  have hGt : M.resᵀ = M.res := by ext a b; exact M.res_symm hL b a
  have hMR : (-Operator.torusAdj3D L - (M.E : ℂ) • 1 - Matrix.diagonal (fun i => -M.diag i)) *
      M.res = 1 := by rw [← MassState.op_eq_negAdj_sub_diag]; exact MassState.op_mul_res hU
  have hRM : M.res * (-Operator.torusAdj3D L - (M.E : ℂ) • 1 -
      Matrix.diagonal (fun i => -M.diag i)) = 1 := by
    rw [← MassState.op_eq_negAdj_sub_diag]; exact MassState.res_mul_op hU
  have hw := (ward_complex_symm_entry_eq (negTorusAdj3D_props L hL).1 M.E hGt hMR hRM i i).2
  have hw' : (M.res i i).im = ∑ j, (-M.diag j).im * ‖M.res i j‖ ^ 2 := by
    have h2 : ((M.res i i).im : ℂ) = ((∑ j, (-M.diag j).im * ‖M.res i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hw]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    exact_mod_cast h2
  rw [hw', ← Finset.sum_subset (Finset.subset_univ M.act) fun j _ hj => by
    rw [Complex.neg_im, MassState.diag_im_term hj]; simp]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Complex.neg_im, MassState.diag_im_act hj]; ring

/-- **Port masses at exact reset**: `p_i ∑_j F_ij p_j = p_i²`. -/
theorem portMass_eq_sq (hL : 3 ≤ L) (st : GlobalStageState L) (hU : IsUnit st.fullOp.det)
    (ht : 0 ≤ st.t)
    (hA : ∀ i ∈ st.activeSet, st.siteA i ≠ 0) (hreset : ∀ i ∈ st.activeSet, st.siteU i = 0)
    (i : {i // i ∈ st.activeSet}) :
    st.siteP i.1 * ∑ j, st.activeF i j * st.siteP j.1 = st.siteP i.1 ^ 2 := by
  have hm := MassState.matches_ofStage st
  have hres := hm.res_eq
  have hward : (st.fullRes i.1 i.1).im =
      ∑ j ∈ st.activeSet, st.t * (st.site j).rExact.im * ‖st.fullRes i.1 j‖ ^ 2 := by
    have hop : (MassState.ofStage st).op = st.fullOp := by
      unfold MassState.op GlobalStageState.fullOp
      rw [show (MassState.ofStage st).diag = st.physDiag from funext hm.diag_eq]; rfl
    have h := ward_row hL (M := MassState.ofStage st) (by rw [hop]; exact hU) i.1
    rw [hres, hm.act_eq] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    change 1 * st.t * (st.site j).rExact.im * _ = _; ring
  have hAi : 0 < ‖st.siteA i.1‖ := norm_pos_iff.mpr (hA i.1 i.2)
  -- the row sum in terms of `Im G_ii`
  have hrow : ∑ j, st.activeF i j * st.siteP j.1 =
      ‖st.siteA i.1‖ * ((st.fullRes i.1 i.1).im -
        st.t * (st.site i.1).rExact.im * ‖st.fullRes i.1 i.1‖ ^ 2) +
          st.t * ‖st.siteWdiag i.1‖ ^ 2 * st.siteP i.1 := by
    rw [hward, ← Finset.sum_coe_sort st.activeSet, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j : {j // j ∈ st.activeSet} =>
        st.t * (st.site j.1).rExact.im * ‖st.fullRes i.1 j.1‖ ^ 2) (Finset.mem_univ i),
      add_sub_cancel_left, add_comm]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hAj : ‖st.siteA j.1‖ ≠ 0 := norm_ne_zero_iff.mpr (hA j.1 j.2)
      unfold GlobalStageState.activeF GlobalStageState.activeK GlobalStageState.siteP pSite
      rw [ite_eq_right hij, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ht]
      field_simp
    · unfold GlobalStageState.activeF GlobalStageState.activeK
      rw [ite_eq_left rfl, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht]
  have hU0 := hreset i.1 i.2
  have key : ∑ j, st.activeF i j * st.siteP j.1 = st.siteP i.1 := by
    rw [hrow]
    by_cases hk : (st.site i.1).kind = .coupled
    · have hW : st.siteWdiag i.1 = 0 := by
        unfold GlobalStageState.siteWdiag; rw [ite_eq_left hk, hU0]
      have hAeq : st.siteA i.1 = Replay.A_coupled (st.site i.1).a st.t (st.site i.1).rExact := by
        unfold GlobalStageState.siteA; rw [ite_eq_left hk]
      have hG : st.fullRes i.1 i.1 = (st.site i.1).rExact / st.siteA i.1 := by
        unfold GlobalStageState.siteU at hU0
        rw [ite_eq_left hk] at hU0
        unfold Replay.U_coupled at hU0
        rw [← hAeq] at hU0
        rw [eq_div_iff (hA i.1 i.2), mul_comm]; exact sub_eq_zero.mp hU0
      have h1 := im_div_A (st.site i.1).a st.t (st.site i.1).rExact
      rw [← hAeq] at h1
      rw [hW, hG, h1, norm_div, norm_zero]
      unfold GlobalStageState.siteP pSite
      field_simp; ring
    · have hAeq : st.siteA i.1 = ((st.site i.1).ℓ : ℂ) := by
        unfold GlobalStageState.siteA; rw [ite_eq_right hk]
      have hℓ : ((st.site i.1).ℓ : ℂ) ≠ 0 := hAeq ▸ hA i.1 i.2
      have hW : st.siteWdiag i.1 = (st.site i.1).rExact / ((st.site i.1).ℓ : ℂ) := by
        unfold GlobalStageState.siteWdiag; rw [ite_eq_right hk]
        unfold GlobalStageState.siteU at hU0
        rw [ite_eq_right hk] at hU0
        unfold Replay.U_aux at hU0
        exact sub_eq_zero.mp hU0
      have hG : st.fullRes i.1 i.1 = (st.site i.1).rExact / (((st.site i.1).ℓ ^ 2 : ℝ) : ℂ) := by
        unfold GlobalStageState.siteWdiag at hW; rw [ite_eq_right hk] at hW
        push_cast
        field_simp at hW ⊢
        linear_combination hW
      have hℓr : (st.site i.1).ℓ ≠ 0 := by exact_mod_cast hℓ
      have habs : |(st.site i.1).ℓ| ^ 2 = (st.site i.1).ℓ ^ 2 := sq_abs _
      rw [hW, hG, Complex.div_ofReal_im, norm_div, norm_div, Complex.norm_real, Complex.norm_real]
      unfold GlobalStageState.siteP pSite
      rw [hAeq, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
      have h0 : |(st.site i.1).ℓ| ≠ 0 := abs_ne_zero.mpr hℓr
      rw [← habs]
      field_simp; ring
  rw [key]; ring

/-! ### Comparison weights along the sweep -/

/-- The comparison weight of a survivor changes in at most `m` steps (its preconversion and its slot),
each time by at most a factor `1 + ε` in `p⁻²`. -/
structure WeightPath (n : ℕ) (M : ℕ → MassState L) (m : ℕ) (ε : ℝ) : Prop where
  step : ∀ k < n, ∀ i ∈ (M (k + 1)).act,
    (massP (M k) i)⁻¹ ^ 2 ≤ (1 + ε) * (massP (M (k + 1)) i)⁻¹ ^ 2
  count : ∀ i ∈ (M n).act,
    ((Finset.range n).filter fun k => massP (M (k + 1)) i ≠ massP (M k) i).card ≤ m

/-- **`hp_out_rel` from the steps**, with `1 + ε_p = (1 + ε)^m`. -/
theorem p_ratio_of_path {n m : ℕ} {M : ℕ → MassState L} {ε : ℝ} (hε : 0 ≤ ε)
    (h : WeightPath n M m ε) (hanti : ∀ k < n, (M (k + 1)).act ⊆ (M k).act) {i : Torus3D L}
    (hi : i ∈ (M n).act) : (massP (M 0) i)⁻¹ ^ 2 ≤ (1 + ε) ^ m * (massP (M n) i)⁻¹ ^ 2 := by
  have hact : ∀ j, ∀ k, k + j = n → i ∈ (M k).act := by
    intro j
    induction j with
    | zero => intro k hk; rw [add_zero] at hk; rw [hk]; exact hi
    | succ j ih => intro k hk; exact hanti k (by omega) (ih (k + 1) (by omega))
  have key : ∀ k ≤ n, (massP (M 0) i)⁻¹ ^ 2 ≤
      (1 + ε) ^ ((Finset.range k).filter fun k => massP (M (k + 1)) i ≠ massP (M k) i).card *
        (massP (M k) i)⁻¹ ^ 2 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_succ_le hk)
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hc
      · rw [Finset.card_insert_of_notMem (by simp), pow_succ (1 + ε), mul_assoc]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (h.step k hk i (hact (n - (k + 1)) (k + 1) (by omega))) (by positivity))
      · rw [not_not.mp hc]; exact h1
  refine (key n le_rfl).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact pow_le_pow_right₀ (by linarith) (h.count i hi)

/-! ### The forms at the endpoint -/

/-- **Sharp and broad form at the sweep endpoint**, with
free entering constants. -/
theorem mid_forms_of_hX (P : ScaleParams) (st_in st_sw : GlobalStageState L)
    (hS : st_sw.activeSet ⊆ st_in.activeSet) (ht' : st_sw.t = P.q * st_in.t) (ht0' : st_sw.t0 = st_in.t0)
    (hb : 0 ≤ st_in.t0 * st_in.t) {ε_L ε_p y c_b C_b C_s : ℝ} (hεL0 : 0 ≤ ε_L) (hεL1 : ε_L < 1)
    (hy : 0 ≤ y) (hcb : 0 < c_b)
    (hp : ∀ i ∈ st_in.activeSet, 0 < st_in.siteP i)
    (hFsym : ∀ i j, st_in.activeF i j = st_in.activeF j i)
    (hM : ∀ i : {i // i ∈ st_in.activeSet},
      st_in.siteP i.1 * ∑ j, st_in.activeF i j * st_in.siteP j.1 = st_in.siteP i.1 ^ 2)
    (hp_out : ∀ i ∈ st_sw.activeSet, (st_in.siteP i)⁻¹ ^ 2 ≤ (1 + ε_p) * (st_sw.siteP i)⁻¹ ^ 2)
    (hp_broad : ∀ i ∈ st_in.activeSet, c_b ≤ (st_in.siteP i)⁻¹ ^ 2 ∧ (st_in.siteP i)⁻¹ ^ 2 ≤ C_b)
    (hbroad_in : ∀ z : {i // i ∈ st_in.activeSet} → ℂ, (∑ i, z i = 0) →
      c_b * (Traces.vecNormSq z + st_in.t0 * st_in.t * torusInvLap L (st_in.zeroPadActive z)) ≤
          st_in.activeInvForm z ∧
        st_in.activeInvForm z ≤
          C_b * (Traces.vecNormSq z + st_in.t0 * st_in.t * torusInvLap L (st_in.zeroPadActive z)))
    (hsharp_in : GapCForm.SharpMid st_in (1 + y) C_s)
    (hX_rel : ∀ z : {i // i ∈ st_sw.activeSet} → ℂ, (∑ i, z i = 0) →
      let zA : {i // i ∈ st_in.activeSet} → ℂ := fun i => if hi : i.1 ∈ st_sw.activeSet then z ⟨i.1, hi⟩ else 0
      (1 + ε_L)⁻¹ * (P.q * SweepCommit.dualForm (twoPortDirichlet P.w P.q (fun i => st_in.siteP i.1) st_in.activeF) (Sum.elim 0 zA)) ≤
          st_sw.activeInvForm z ∧
        st_sw.activeInvForm z ≤
          (1 - ε_L)⁻¹ * (P.q * SweepCommit.dualForm (twoPortDirichlet P.w P.q (fun i => st_in.siteP i.1) st_in.activeF) (Sum.elim 0 zA))) :
    GapCForm.SharpMid st_sw ((1 - ε_L)⁻¹ * ((1 + ε_p) * (1 + P.q * y))) ((1 - ε_L)⁻¹ * C_s) ∧
      ∀ u : {i // i ∈ st_sw.activeSet} → ℂ, (∑ i, u i = 0) →
        ((1 + ε_L)⁻¹ * c_b) * (Traces.vecNormSq u + st_sw.t0 * st_sw.t * torusInvLap L (st_sw.zeroPadActive u)) ≤
            st_sw.activeInvForm u ∧
          st_sw.activeInvForm u ≤
            ((1 - ε_L)⁻¹ * C_b) * (Traces.vecNormSq u + st_sw.t0 * st_sw.t * torusInvLap L (st_sw.zeroPadActive u)) := by
  have hq := P.hq0
  have hw := P.hw_pos
  have hDnn : ∀ f, 0 ≤ portDirichlet (fun i : {i // i ∈ st_in.activeSet} => st_in.siteP i.1) st_in.activeF f :=
    activeDirichlet_nonneg st_in fun i hi => (hp i hi).le
  have hlow : ∀ z : {i // i ∈ st_in.activeSet} → ℂ, ∑ i, z i = 0 → c_b * Traces.vecNormSq z ≤
      SweepCommit.dualForm (portDirichlet (fun i => st_in.siteP i.1) st_in.activeF) z := fun z hz => by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hcb.le) (hbroad_in z hz).1
    have := mul_nonneg hb (GapALegal.invLap_nonneg L (st_in.zeroPadActive z))
    linarith
  have hLpos : 0 ≤ (1 - ε_L)⁻¹ := inv_nonneg.2 (by linarith)
  have hLneg : 0 ≤ (1 + ε_L)⁻¹ := inv_nonneg.2 (by linarith)
  -- exact form at the endpoint, before the signed errors
  have hmain : ∀ u : {i // i ∈ st_sw.activeSet} → ℂ, (∑ i, u i = 0) →
      ∃ X : ℝ, ((1 + ε_L)⁻¹ * (P.q * X + P.w * ∑ i, (st_in.siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2) ≤ st_sw.activeInvForm u ∧
        st_sw.activeInvForm u ≤ (1 - ε_L)⁻¹ * (P.q * X + P.w * ∑ i, (st_in.siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2)) ∧
        (c_b * (Traces.vecNormSq u + st_in.t0 * st_in.t * torusInvLap L (st_sw.zeroPadActive u)) ≤ X ∧
          X ≤ C_b * (Traces.vecNormSq u + st_in.t0 * st_in.t * torusInvLap L (st_sw.zeroPadActive u))) ∧
        X ≤ (1 + y) * (∑ i, (st_in.siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2) +
          C_s * st_in.t * torusInvLap L (st_sw.zeroPadActive u) := by
    intro u hu
    let zA : {i // i ∈ st_in.activeSet} → ℂ := fun i => if hi : i.1 ∈ st_sw.activeSet then u ⟨i.1, hi⟩ else 0
    have hsum : ∀ {R : Type} [AddCommMonoid R] (h : {i // i ∈ st_in.activeSet} → R),
        (∀ i, i.1 ∉ st_sw.activeSet → h i = 0) →
          ∑ i, h i = ∑ b : {i // i ∈ st_sw.activeSet}, h ⟨b.1, hS b.2⟩ := fun h hh => by
      have hinj : Function.Injective fun b : {i // i ∈ st_sw.activeSet} =>
          (⟨b.1, hS b.2⟩ : {i // i ∈ st_in.activeSet}) := fun a b hab =>
        Subtype.ext (congrArg (fun i : {i // i ∈ st_in.activeSet} => i.1) hab)
      rw [← Finset.sum_image (s := Finset.univ) (f := h) fun a _ b _ hab => hinj hab]
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hh i fun hmem => hi ?_).symm
      exact Finset.mem_image.mpr ⟨⟨i.1, hmem⟩, Finset.mem_univ _, rfl⟩
    have hzA : ∀ b : {i // i ∈ st_sw.activeSet}, zA ⟨b.1, hS b.2⟩ = u b := fun b => by simp [zA, b.2]
    have hzA0 : ∀ i, i.1 ∉ st_sw.activeSet → zA i = 0 := fun i hi => by simp [zA, hi]
    have hneut : ∑ i, zA i = 0 := by
      rw [hsum zA hzA0, ← hu]; exact Finset.sum_congr rfl fun b _ => hzA b
    have hpad : st_in.zeroPadActive zA = st_sw.zeroPadActive u := by
      funext x
      unfold GlobalStageState.zeroPadActive
      by_cases h1 : x ∈ st_sw.activeSet
      · simp [zA, h1, hS h1]
      · by_cases h2 : x ∈ st_in.activeSet <;> simp [zA, h1, h2]
    have hnorm : Traces.vecNormSq zA = Traces.vecNormSq u := by
      unfold Traces.vecNormSq
      rw [hsum (fun i => ‖zA i‖ ^ 2) fun i hi => by rw [hzA0 i hi]; simp]
      exact Finset.sum_congr rfl fun b _ => by rw [hzA]
    have hdiag : ∑ i, (st_in.siteP i.1)⁻¹ ^ 2 * ‖zA i‖ ^ 2 = ∑ i, (st_in.siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2 := by
      rw [hsum (fun i => (st_in.siteP i.1)⁻¹ ^ 2 * ‖zA i‖ ^ 2) fun i hi => by rw [hzA0 i hi]; simp]
      exact Finset.sum_congr rfl fun b _ => by rw [hzA]
    have hdual := twoPort_dualForm_exact_decomp hw hq P.hwq (fun i : {i // i ∈ st_in.activeSet} => st_in.siteP i.1)
      st_in.activeF hFsym (fun i => by rw [hM i]; exact pow_pos (hp i.1 i.2) 2) 0 zA
      (by rw [zero_add]; exact dualForm_bddAbove_of_lower_bound _ hcb hDnn hlow zA hneut)
    dsimp only at hdual
    have hfl : P.q * ∑ i, (st_in.siteP i.1 * ∑ j, st_in.activeF i j * st_in.siteP j.1)⁻¹ *
        (‖(0 : {i // i ∈ st_in.activeSet} → ℂ) i‖ ^ 2 / P.w + ‖zA i‖ ^ 2 / P.q -
          ‖(0 : {i // i ∈ st_in.activeSet} → ℂ) i + zA i‖ ^ 2) =
        P.w * ∑ i, (st_in.siteP i.1)⁻¹ ^ 2 * ‖zA i‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hM i, Pi.zero_apply, norm_zero, zero_add]
      have h1 : P.w = 1 - P.q := by linarith [P.hwq]
      have h2 := (hp i.1 i.2).ne'
      rw [h1]; field_simp; ring
    have hval : P.q * SweepCommit.dualForm (twoPortDirichlet P.w P.q (fun i => st_in.siteP i.1) st_in.activeF)
        (Sum.elim 0 zA) = P.q * st_in.activeInvForm zA + P.w * ∑ i, (st_in.siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2 := by
      rw [hdual, mul_add, hfl, hdiag, zero_add]; rfl
    refine ⟨st_in.activeInvForm zA, ?_, ?_, ?_⟩
    · have h := hX_rel u hu
      dsimp only at h
      rw [← hval]; exact h
    · have h := hbroad_in zA hneut
      rw [hnorm, hpad] at h; exact h
    · have h := hsharp_in zA hneut
      rw [hdiag, hpad] at h; exact h
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨X, ⟨-, h1⟩, -, h2⟩ := hmain u hu
    set I := torusInvLap L (st_sw.zeroPadActive u)
    set S := ∑ i : {i // i ∈ st_sw.activeSet}, (st_in.siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2
    set S' := ∑ i : {i // i ∈ st_sw.activeSet}, (st_sw.siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2
    have hSS : S ≤ (1 + ε_p) * S' := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hp_out i.1 i.2) (sq_nonneg _)
    have h3 : P.q * X + P.w * S ≤ (1 + P.q * y) * S + C_s * (P.q * st_in.t) * I := by
      have h4 := mul_le_mul_of_nonneg_left h2 hq.le
      have h5 : P.w = 1 - P.q := by linarith [P.hwq]
      rw [h5]; linarith
    have hqy : 0 ≤ 1 + P.q * y := by positivity
    refine h1.trans ((mul_le_mul_of_nonneg_left (h3.trans (add_le_add
      (mul_le_mul_of_nonneg_left hSS hqy) le_rfl)) hLpos).trans (le_of_eq ?_))
    rw [ht']; ring
  · obtain ⟨X, ⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := hmain u hu
    set I := torusInvLap L (st_sw.zeroPadActive u)
    set S := ∑ i : {i // i ∈ st_sw.activeSet}, (st_in.siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2
    have hS1 : c_b * Traces.vecNormSq u ≤ S := by
      unfold Traces.vecNormSq; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hp_broad i.1 (hS i.2)).1 (sq_nonneg _)
    have hS2 : S ≤ C_b * Traces.vecNormSq u := by
      unfold Traces.vecNormSq; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hp_broad i.1 (hS i.2)).2 (sq_nonneg _)
    have h5 : P.w = 1 - P.q := by linarith [P.hwq]
    rw [ht0', ht']
    constructor
    · refine le_trans ?_ h1
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hLneg
      have h6 := mul_le_mul_of_nonneg_left h3 hq.le
      have h7 := mul_le_mul_of_nonneg_left hS1 hw.le
      rw [h5] at h7 ⊢; linarith
    · refine h2.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hLpos
      have h6 := mul_le_mul_of_nonneg_left h4 hq.le
      have h7 := mul_le_mul_of_nonneg_left hS2 hw.le
      rw [h5] at h7 ⊢; linarith

end

end Anderson3D.GapALegalForm
