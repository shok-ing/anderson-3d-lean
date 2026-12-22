import Anderson3D.GapTransInit
import Anderson3D.GapALegalRowConv

/-!
# Transfer stored → exact, 16: deleted blocks of the exact free run

`blk_of_state`: at a state with bounded coordinates, small lag, bounded entries at the cascade sites and a
small row tail outside `Q_0`, the deleted block of the Laplacian is row dominant (Ward identity) and the
deleted block of `1 - K` is close to `1`.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open Anderson3D.GapALegal Anderson3D.OrdinaryTile.GapAPre
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {X : ℝ}

/-- Facts of one state used for its deleted blocks. -/
structure StF (T : TileConfig P H s l) (u g τ : ℝ) (st : TileExecState P H T) : Prop where
  im : ∀ i ∈ st.curSt.activeSet, P.c_r ≤ (st.curSt.site i).rExact.im
  rb : ∀ i ∈ st.curSt.activeSet, ‖(st.curSt.site i).rExact‖ ≤ P.C_r
  A1 : ∀ i ∈ st.curSt.activeSet, P.c_A ≤ ‖tileSiteA T st i‖
  A2 : ∀ i ∈ st.curSt.activeSet, ‖tileSiteA T st i‖ ≤ P.C_A
  m0 : ∀ i ∈ st.curSt.activeSet, P.q ≤ st.portMass i
  m1 : ∀ i ∈ st.curSt.activeSet, st.portMass i ≤ 1
  sq : ∀ i ∈ T.Q_0, i ∈ st.curSt.activeSet → st.sqrtA i * st.sqrtA i = tileSiteA T st i
  inv : tilePhysOp T st * st.fullG = 1
  lag : ∀ i ∈ casR T, i ∈ st.curSt.activeSet → ‖tileDiagU T st i‖ ≤ u
  cap : ∀ i ∈ casR T, i ∈ st.curSt.activeSet → ∀ j ∈ casR T, j ∈ st.curSt.activeSet → ‖st.fullG i j‖ ≤ g
  tail : ∀ i ∈ casR T, i ∈ st.curSt.activeSet → ∑ j ∈ st.curSt.activeSet \ T.Q_0, ‖st.fullG i j‖ ^ 2 ≤ τ

/-- Numerical room of the deleted blocks; `N` bounds the number of sites of a cascade. -/
structure BlkNum (T : TileConfig P H s l) (X u g τ N : ℝ) : Prop where
  card : (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) ≤ N
  dom : X⁻¹ ≤ P.c_r / P.C_A ^ 2 - u / P.c_A - N * (T.t * P.C_r * g ^ 2) - P.C_r * τ
  ker : 2 * (2 * N * (T.t * (P.C_A * g + P.C_r) ^ 2)) ≤ 1

section State
variable {u g τ N : ℝ} {st : TileExecState P H T}

lemma StF.res (F : StF T u g τ st) : (msOf st).res = st.fullG := by
  unfold MassState.res; rw [msOf_op]; exact Matrix.inv_eq_right_inv F.inv

/-- **Lower bound of `Im G_xx`** from the lag. -/
lemma StF.imG (F : StF T u g τ st) {x : Torus3D H.L} (hc : x ∈ casR T) (hx : x ∈ st.curSt.activeSet) :
    P.c_r / P.C_A ^ 2 - u / P.c_A ≤ (st.fullG x x).im := by
  have hcA := P.hcA_pos
  have a1 := F.A1 x hx
  have a2 := F.A2 x hx
  have ha0 : 0 < ‖tileSiteA T st x‖ := hcA.trans_le a1
  have hne : tileSiteA T st x ≠ 0 := norm_pos_iff.mp ha0
  have hr := F.im x hx
  have hcr := P.hcr_pos
  have h1 : tileDiagU T st x = tileSiteA T st x * st.fullG x x - (msOf st).rho x := by
    have := (msOf st).U_eq x
    rw [F.res] at this
    rw [← msOf_A, ← this]
    unfold MassState.U tileDiagU; rw [F.res]; rfl
  have h2 : st.fullG x x = tileDiagU T st x / tileSiteA T st x + (msOf st).rho x / tileSiteA T st x := by
    rw [h1]; field_simp; ring
  have h3 : -(u / P.c_A) ≤ (tileDiagU T st x / tileSiteA T st x).im := by
    have h4 : ‖tileDiagU T st x / tileSiteA T st x‖ ≤ u / P.c_A := by
      rw [norm_div]
      exact div_le_div₀ ((norm_nonneg _).trans (F.lag x hc hx)) (F.lag x hc hx) hcA a1
    linarith [(abs_le.mp ((Complex.abs_im_le_norm _).trans h4)).1]
  have hm : (st.curSt.site x).rExact.im / ‖tileSiteA T st x‖ ^ 2 ≤ ((msOf st).rho x / tileSiteA T st x).im := by
    have hr0 : 0 ≤ (st.curSt.site x).rExact.im := by linarith
    by_cases hk : (st.curSt.site x).kind = .coupled
    · have e1 : (msOf st).rho x = (st.curSt.site x).rExact := ite_eq_left hk
      have e2 : tileSiteA T st x = Replay.A_coupled (st.curSt.site x).a (st.portMass x * T.t) (st.curSt.site x).rExact := by
        unfold tileSiteA; exact ite_eq_left hk
      rw [e1, e2, im_div_A]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have : 0 ≤ st.portMass x * T.t * ‖(st.curSt.site x).rExact‖ ^ 2 :=
        mul_nonneg (mul_nonneg (P.hq0.le.trans (F.m0 x hx)) T.t_pos.le) (sq_nonneg _)
      nlinarith
    · have e1 : (msOf st).rho x = (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ) := ite_eq_right hk
      have e2 : tileSiteA T st x = ((st.curSt.site x).ℓ : ℂ) := by unfold tileSiteA; exact ite_eq_right hk
      rw [e1, e2, div_div, ← Complex.ofReal_mul, Complex.div_ofReal_im, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two]
  have h5 : P.c_r / P.C_A ^ 2 ≤ (st.curSt.site x).rExact.im / ‖tileSiteA T st x‖ ^ 2 :=
    div_le_div₀ (by linarith) hr (by positivity) (pow_le_pow_left₀ ha0.le a2 2)
  rw [h2, Complex.add_im]; linarith

/-- Ward identity on a row. -/
lemma StF.ward (F : StF T u g τ st) (hL : 3 ≤ H.L) (x : Torus3D H.L) :
    (st.fullG x x).im = ∑ j ∈ st.curSt.activeSet,
      st.portMass j * (T.t * (st.curSt.site j).rExact.im * ‖st.fullG x j‖ ^ 2) := by
  set M := msOf st with hM
  have hU : IsUnit M.op.det := by
    rw [hM, msOf_op]; exact (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ F.inv)
  have hGt : M.resᵀ = M.res := by ext a b; exact M.res_symm hL b a
  have hMR : (-Operator.torusAdj3D H.L - (M.E : ℂ) • 1 - Matrix.diagonal (fun i => -M.diag i)) *
      M.res = 1 := by rw [← MassState.op_eq_negAdj_sub_diag]; exact MassState.op_mul_res hU
  have hRM : M.res * (-Operator.torusAdj3D H.L - (M.E : ℂ) • 1 -
      Matrix.diagonal (fun i => -M.diag i)) = 1 := by
    rw [← MassState.op_eq_negAdj_sub_diag]; exact MassState.res_mul_op hU
  have hw := (TrialUpdates.ward_complex_symm_entry_eq (SweepReset.negTorusAdj3D_props H.L hL).1 M.E hGt hMR hRM x x).2
  have hw' : (M.res x x).im = ∑ j, (-M.diag j).im * ‖M.res x j‖ ^ 2 := by
    have h2 : ((M.res x x).im : ℂ) = ((∑ j, (-M.diag j).im * ‖M.res x j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hw]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    exact_mod_cast h2
  rw [← F.res, hw', ← Finset.sum_subset (Finset.subset_univ st.curSt.activeSet)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Complex.neg_im, MassState.diag_im_act (M := M) hj]
    change - -(st.portMass j * T.t * (st.curSt.site j).rExact.im) * _ = _
    ring
  · intro j _ hj
    rw [Complex.neg_im, MassState.diag_im_term (M := M) hj, neg_zero, zero_mul]

/-- Row sum over `Q_0` off a small set. -/
lemma StF.low (F : StF T u g τ st) (hL : 3 ≤ H.L) (hn : BlkNum T X u g τ N) {Z : Finset (Torus3D H.L)}
    (hZ : ∀ z ∈ Z, z ∈ st.curSt.activeSet ∧ z ∈ casR T) (hc : (Z.card : ℝ) ≤ N)
    {x : Torus3D H.L} (hxc : x ∈ casR T) (hx : x ∈ st.curSt.activeSet) :
    X⁻¹ ≤ ∑ j ∈ (st.curSt.activeSet ∩ T.Q_0) \ Z, T.t * (st.curSt.site j).rExact.im * ‖st.fullG x j‖ ^ 2 := by
  have ht := T.t_pos
  have hcr := P.hcr_pos
  set v : Torus3D H.L → ℝ := fun j => T.t * (st.curSt.site j).rExact.im * ‖st.fullG x j‖ ^ 2 with hv
  have him : ∀ j ∈ st.curSt.activeSet, 0 ≤ (st.curSt.site j).rExact.im ∧ (st.curSt.site j).rExact.im ≤ P.C_r := fun j hj =>
    ⟨hcr.le.trans (F.im j hj), (Complex.im_le_norm _).trans (F.rb j hj)⟩
  have hCr : 0 ≤ P.C_r := (him x hx).1.trans (him x hx).2
  have v0 : ∀ j ∈ st.curSt.activeSet, 0 ≤ v j := fun j hj => mul_nonneg (mul_nonneg ht.le (him j hj).1) (sq_nonneg _)
  have mv : ∀ j ∈ st.curSt.activeSet, st.portMass j * v j ≤ v j := fun j hj => mul_le_of_le_one_left (v0 j hj) (F.m1 j hj)
  have h1 := F.ward hL x
  have hsplit : ∑ j ∈ st.curSt.activeSet, st.portMass j * v j ≤
      ∑ j ∈ (st.curSt.activeSet ∩ T.Q_0) \ Z, v j + ∑ j ∈ Z, v j + ∑ j ∈ st.curSt.activeSet \ T.Q_0, v j := by
    refine (Finset.sum_le_sum mv).trans ?_
    rw [← Finset.sum_inter_add_sum_sdiff st.curSt.activeSet T.Q_0]
    refine add_le_add ?_ le_rfl
    rw [← Finset.sum_inter_add_sum_sdiff (st.curSt.activeSet ∩ T.Q_0) Z, add_comm]
    refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j hj _ => v0 j (hZ j hj).1)
  have hZs : ∑ j ∈ Z, v j ≤ N * (T.t * P.C_r * g ^ 2) := by
    refine (Finset.sum_le_card_nsmul Z v (T.t * P.C_r * g ^ 2) fun j hj => ?_).trans ?_
    · obtain ⟨ja, jc⟩ := hZ j hj
      exact mul_le_mul (mul_le_mul_of_nonneg_left (him j ja).2 ht.le)
        (pow_le_pow_left₀ (norm_nonneg _) (F.cap x hxc hx j jc ja) 2) (sq_nonneg _) (mul_nonneg ht.le hCr)
    · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg ht.le hCr) (sq_nonneg _))
  have hTs : ∑ j ∈ st.curSt.activeSet \ T.Q_0, v j ≤ P.C_r * τ := by
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) ((Finset.mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left (F.tail x hxc hx) hCr))
    have ja := (Finset.mem_sdiff.1 hj).1
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (mul_le_of_le_one_left (him j ja).1 T.t_le_one).trans (him j ja).2
  have h2 := F.imG hxc hx
  have h3 := hn.dom
  rw [h1] at h2
  linarith

/-! ### Ports -/

lemma port_ext {a b : PortIdx T} (h1 : portSite T a = portSite T b) (h2 : portIsBit T a = portIsBit T b) : a = b := by
  unfold portSite at h1
  unfold portIsBit at h2
  apply finSumFinEquiv.symm.injective
  revert h1 h2
  cases finSumFinEquiv.symm a with
  | inl i =>
    cases finSumFinEquiv.symm b with
    | inl j => intro h1 _; exact congrArg Sum.inl (T.Q_0.equivFin.symm.injective (Subtype.ext h1))
    | inr j => intro _ h2; exact absurd h2 (by simp)
  | inr i =>
    cases finSumFinEquiv.symm b with
    | inl j => intro _ h2; exact absurd h2 (by simp)
    | inr j => intro h1 _; exact congrArg Sum.inr (T.Q_0.equivFin.symm.injective (Subtype.ext h1))

lemma port_card {V : Finset (PortIdx T)} {Z : Finset (Torus3D H.L)} (h : ∀ p ∈ V, portSite T p ∈ Z) :
    V.card ≤ 2 * Z.card := by
  have h1 : V.card ≤ (Z ×ˢ (Finset.univ : Finset Bool)).card :=
    Finset.card_le_card_of_injOn (fun p => (portSite T p, portIsBit T p))
      (fun p hp => Finset.mem_coe.2 (Finset.mem_product.2 ⟨h p hp, Finset.mem_univ _⟩))
      (fun a _ b _ hab => port_ext (congrArg Prod.fst hab) (congrArg Prod.snd hab))
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h1
  omega

lemma exists_reserve {y : Torus3D H.L} (hy : y ∈ T.Q_0) : ∃ p : PortIdx T, portSite T p = y ∧ portIsBit T p = false := by
  refine ⟨finSumFinEquiv (Sum.inl (T.Q_0.equivFin ⟨y, hy⟩)), ?_, ?_⟩
  · unfold portSite; simp
  · unfold portIsBit; simp

lemma mass2_act {p : PortIdx T} (h : 0 < tilePortMass2 T st p) : portSite T p ∈ st.curSt.activeSet := by
  by_contra hc
  have : tilePortMass2 T st p = 0 := ite_eq_left hc
  linarith

lemma StF.mass2 (F : StF T u g τ st) (p : PortIdx T) : 0 ≤ tilePortMass2 T st p ∧ tilePortMass2 T st p ≤ 1 := by
  have h1 := P.hq0
  have h2 := P.hq_lt1
  have h3 := P.hw_pos
  have h4 := P.hw_lt_quarter
  unfold tilePortMass2
  dsimp only
  split_ifs with ha hb hc hc
  · exact ⟨h3.le, by linarith⟩
  · exact ⟨h1.le, h2.le⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨h1.le.trans (F.m0 _ ha), F.m1 _ ha⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma StF.mass2_low (F : StF T u g τ st) (hq : X⁻¹ ≤ P.q) (hw : X⁻¹ ≤ P.w) {p : PortIdx T} (h : 0 < tilePortMass2 T st p) :
    X⁻¹ ≤ tilePortMass2 T st p := by
  have ha := mass2_act h
  unfold tilePortMass2 at h ⊢
  dsimp only at h ⊢
  rw [ite_eq_right (not_not.2 ha)] at h ⊢
  split_ifs at h ⊢
  · exact hw
  · exact hq
  · exact absurd h (lt_irrefl _)
  · exact hq.trans (F.m0 _ ha)

lemma StF.mass2_res (F : StF T u g τ st) {p : PortIdx T} (ha : portSite T p ∈ st.curSt.activeSet)
    (hb : portIsBit T p = false) : P.q ≤ tilePortMass2 T st p := by
  unfold tilePortMass2
  dsimp only
  rw [ite_eq_right (not_not.2 ha)]
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · exact le_rfl
  · exact F.m0 _ ha

/-- `|T_ab|²` through `W`. -/
lemma F_eq {a b : PortIdx T} (ha : portSite T a ∈ st.curSt.activeSet)
    (hb : portSite T b ∈ st.curSt.activeSet) : TrialUpdates.entryF (tilePortT T st) a b =
      Real.sqrt (tilePortMass2 T st a) * Real.sqrt (tilePortMass2 T st b) *
        (T.t * ‖tilePhysW T st (portSite T a) (portSite T b)‖ ^ 2) := by
  unfold TrialUpdates.entryF tilePortT TrialUpdates.portT tilePhysH
  rw [ite_eq_left ⟨ha, hb⟩, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, TrialUpdates.qrt_sq, TrialUpdates.qrt_sq, Real.sq_sqrt T.t_pos.le]

/-- Off the diagonal the edge weights are damped squares of the inverse. -/
lemma StF.edge (F : StF T u g τ st) {a b : PortIdx T} (ha : portSite T a ∈ st.curSt.activeSet)
    (hb : portSite T b ∈ st.curSt.activeSet) (hab : portSite T a ≠ portSite T b) :
    edgeW T st a b = tilePortMass2 T st a * (st.curSt.site (portSite T a)).rExact.im * (tilePortMass2 T st b *
      (T.t * (st.curSt.site (portSite T b)).rExact.im * ‖st.fullG (portSite T a) (portSite T b)‖ ^ 2)) := by
  have hcA := P.hcA_pos
  set x := portSite T a with hx
  set y := portSite T b with hy
  have nx : ‖tileSiteA T st x‖ ≠ 0 := (hcA.trans_le (F.A1 x ha)).ne'
  have ny : ‖tileSiteA T st y‖ ≠ 0 := (hcA.trans_le (F.A1 y hb)).ne'
  have qx : ‖st.sqrtA x‖ ^ 2 = ‖tileSiteA T st x‖ := by rw [pow_two, ← norm_mul, F.sq x (portSite_Q0 a) ha]
  have qy : ‖st.sqrtA y‖ ^ 2 = ‖tileSiteA T st y‖ := by rw [pow_two, ← norm_mul, F.sq y (portSite_Q0 b) hb]
  have hW : ‖tilePhysW T st x y‖ ^ 2 = ‖tileSiteA T st x‖ * ‖st.fullG x y‖ ^ 2 * ‖tileSiteA T st y‖ := by
    have : tilePhysW T st x y = st.sqrtA x * st.fullG x y * st.sqrtA y := by
      unfold tilePhysW TrialUpdates.physW
      rw [ite_eq_right fun h => hab h.1, sub_zero]
    rw [this, norm_mul, norm_mul, mul_pow, mul_pow, qx, qy]
  have sa := Real.mul_self_sqrt (F.mass2 a).1
  have sb := Real.mul_self_sqrt (F.mass2 b).1
  unfold edgeW
  rw [F_eq ha hb]
  unfold tilePortP TrialUpdates.portP TrialUpdates.pSite
  rw [← hx, ← hy, hW]
  generalize Real.sqrt (tilePortMass2 T st a) = α at sa ⊢
  generalize Real.sqrt (tilePortMass2 T st b) = β at sb ⊢
  rw [← sa, ← sb]
  field_simp

lemma StF.edge_nonneg (F : StF T u g τ st) (a b : PortIdx T) : 0 ≤ edgeW T st a b := by
  have hP : ∀ p : PortIdx T, 0 ≤ tilePortP T st p := fun p => by
    unfold tilePortP TrialUpdates.portP TrialUpdates.pSite
    by_cases h : portSite T p ∈ st.curSt.activeSet
    · exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (P.hcr_pos.le.trans (F.im _ h)) (norm_nonneg _))
    · have : tilePortMass2 T st p = 0 := ite_eq_left h
      rw [this, Real.sqrt_zero, zero_mul]
  unfold edgeW
  exact mul_nonneg (mul_nonneg (hP a) (hP b)) (sq_nonneg _)

/-- **Deleted blocks of one state.** -/
theorem blk_of_state (hX : 2 ≤ X) (F : StF T u g τ st) (hL : 3 ≤ H.L) (hq : X⁻¹ ≤ P.q) (hw : X⁻¹ ≤ P.w) (hcr : X⁻¹ ≤ P.c_r)
    (hn : BlkNum T X u g τ N) {V : Finset (PortIdx T)} (hV : DelP T st V) : BlkOK T X st V := by
  have hX0 : 0 < X := by linarith
  have hXi := inv_pos.mpr hX0
  have ht := T.t_pos
  obtain ⟨Z, hZ, hVZ, hZc⟩ := hV
  have hZ' : ∀ z ∈ Z, z ∈ st.curSt.activeSet ∧ z ∈ casR T := fun z hz => ⟨mem_act.2 (hZ z hz).1, (hZ z hz).2⟩
  have hZN : (Z.card : ℝ) ≤ N := le_trans (by exact_mod_cast hZc) hn.card
  have hVN : (Fintype.card {a // a ∈ V} : ℝ) ≤ 2 * N := by
    rw [Fintype.card_coe]
    have := port_card fun p hp => (hVZ p hp).1
    have h2 : (V.card : ℝ) ≤ 2 * Z.card := by exact_mod_cast this
    linarith
  have hC : ∀ p ∈ V, portSite T p ∈ st.curSt.activeSet ∧ portSite T p ∈ casR T := fun p hp => hZ' _ (hVZ p hp).1
  -- the kernel block
  have hK : ∀ i j : {a // a ∈ V}, ‖(1 : Matrix {a // a ∈ V} {a // a ∈ V} ℂ) i j - kVV T st V i j‖ ≤
      T.t * (P.C_A * g + P.C_r) ^ 2 := by
    intro i j
    obtain ⟨xa, xc⟩ := hC i.1 i.2
    obtain ⟨ya, yc⟩ := hC j.1 j.2
    rw [kVV_apply, sub_sub_cancel]
    have h1 : ‖TrialUpdates.entryK (tilePortT T st) i.1 j.1‖ = TrialUpdates.entryF (tilePortT T st) i.1 j.1 := by
      unfold TrialUpdates.entryK TrialUpdates.entryF; rw [norm_pow]
    rw [h1, F_eq xa ya]
    have hs : ∀ p : PortIdx T, Real.sqrt (tilePortMass2 T st p) ≤ 1 := fun p => Real.sqrt_le_one.mpr (F.mass2 p).2
    have hCA : 0 ≤ P.C_A := (norm_nonneg _).trans (F.A2 _ xa)
    have hW : ‖tilePhysW T st (portSite T i.1) (portSite T j.1)‖ ≤ P.C_A * g + P.C_r := by
      have hCr : 0 ≤ P.C_r := (norm_nonneg _).trans (F.rb _ xa)
      have qx : ‖st.sqrtA (portSite T i.1)‖ ^ 2 ≤ P.C_A := by
        rw [pow_two, ← norm_mul, F.sq _ (portSite_Q0 i.1) xa]; exact F.A2 _ xa
      have qy : ‖st.sqrtA (portSite T j.1)‖ ^ 2 ≤ P.C_A := by
        rw [pow_two, ← norm_mul, F.sq _ (portSite_Q0 j.1) ya]; exact F.A2 _ ya
      have qq : ‖st.sqrtA (portSite T i.1)‖ * ‖st.sqrtA (portSite T j.1)‖ ≤ P.C_A := by
        nlinarith [sq_nonneg (‖st.sqrtA (portSite T i.1)‖ - ‖st.sqrtA (portSite T j.1)‖)]
      unfold tilePhysW TrialUpdates.physW
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul]
        calc _ = ‖st.sqrtA (portSite T i.1)‖ * ‖st.sqrtA (portSite T j.1)‖ * ‖st.fullG (portSite T i.1) (portSite T j.1)‖ := by ring
          _ ≤ _ := mul_le_mul qq (F.cap _ xc xa _ yc ya) (norm_nonneg _) hCA
      · split_ifs
        · exact F.rb _ xa
        · rw [norm_zero]; exact hCr
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hW 2
    have h3 : 0 ≤ T.t * ‖tilePhysW T st (portSite T i.1) (portSite T j.1)‖ ^ 2 := mul_nonneg ht.le (sq_nonneg _)
    calc _ ≤ 1 * (T.t * ‖tilePhysW T st (portSite T i.1) (portSite T j.1)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (Real.sqrt_nonneg _) (hs _)).trans (hs _)) h3
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left h2 ht.le
  have h1n : Traces.OpNormLe (1 : Matrix {a // a ∈ V} {a // a ∈ V} ℂ)⁻¹ 1 := by
    rw [inv_one]; exact ⟨zero_le_one, fun v => by rw [Matrix.one_mulVec, one_mul]⟩
  obtain ⟨k1, k2, _⟩ := inv_pert (K := 1) (mul_nonneg ht.le (sq_nonneg _)) hVN (by rw [Matrix.det_one]; exact isUnit_one)
    h1n hK (by rw [one_mul]; exact hn.ker)
  -- the form block
  have hdd : ∀ i : {a // a ∈ V}, (X ^ 4)⁻¹ ≤ dVV T st V i i - ∑ j ∈ Finset.univ.erase i, |dVV T st V i j| := by
    intro i
    obtain ⟨xa, xc⟩ := hC i.1 i.2
    have : Nonempty (PortIdx T) := ⟨i.1⟩
    have hdiag : dVV T st V i i = ∑ q ∈ Finset.univ.erase i.1, edgeW T st i.1 q := by
      unfold dVV TrialUpdates.graphLaplacian
      rw [ite_eq_left rfl, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i.1), ite_eq_left rfl, zero_add]
      exact Finset.sum_congr rfl fun q hq => ite_eq_right (Finset.mem_erase.1 hq).1
    have hoff : ∑ j ∈ Finset.univ.erase i, |dVV T st V i j| = ∑ q ∈ V.erase i.1, edgeW T st i.1 q := by
      refine Finset.sum_bij (fun j _ => j.1) (fun j hj => Finset.mem_erase.2
        ⟨fun h => (Finset.mem_erase.1 hj).1 (Subtype.ext h), j.2⟩) (fun a _ b _ h => Subtype.ext h)
        (fun q hq => ⟨⟨q, (Finset.mem_erase.1 hq).2⟩, Finset.mem_erase.2
          ⟨fun h => (Finset.mem_erase.1 hq).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩) fun j hj => ?_
      have hne : i.1 ≠ j.1 := fun h => (Finset.mem_erase.1 hj).1 (Subtype.ext h.symm)
      unfold dVV TrialUpdates.graphLaplacian
      rw [ite_eq_right hne, abs_neg, abs_of_nonneg (F.edge_nonneg _ _)]
    have hsub : V.erase i.1 ⊆ Finset.univ.erase i.1 := Finset.erase_subset_erase _ (Finset.subset_univ V)
    rw [hdiag, hoff, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    -- reserve ports off the cascade
    choose! f hf using fun y (hy : y ∈ T.Q_0) => exists_reserve hy
    set S := (st.curSt.activeSet ∩ T.Q_0) \ Z with hS
    have hSm : ∀ y ∈ S, y ∈ st.curSt.activeSet ∧ y ∈ T.Q_0 ∧ y ∉ Z := fun y hy => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hy
      exact ⟨(Finset.mem_inter.1 h1).1, (Finset.mem_inter.1 h1).2, h2⟩
    have hinj : Set.InjOn f S := fun a ha b hb hab => by
      rw [← (hf a (hSm a ha).2.1).1, ← (hf b (hSm b hb).2.1).1, hab]
    have himg : S.image f ⊆ Finset.univ.erase i.1 \ V.erase i.1 := fun q hq => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
      have hyV : f y ∉ V := fun h => (hSm y hy).2.2 (by
        have := (hVZ _ h).1; rwa [(hf y (hSm y hy).2.1).1] at this)
      exact Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨fun h => hyV (h ▸ i.2), Finset.mem_univ _⟩,
        fun h => hyV (Finset.mem_erase.1 h).2⟩
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg himg fun q _ _ => F.edge_nonneg _ _)
    rw [Finset.sum_image hinj]
    have hlow := F.low hL hn hZ' hZN xc xa
    have hbu := F.mass2_low hq hw (hVZ i.1 i.2).2
    have hru := hcr.trans (F.im _ xa)
    have hterm : ∀ y ∈ S, X⁻¹ * X⁻¹ * (X⁻¹ * (T.t * (st.curSt.site y).rExact.im * ‖st.fullG (portSite T i.1) y‖ ^ 2)) ≤
        edgeW T st i.1 (f y) := fun y hy => by
      obtain ⟨y1, y2, y3⟩ := hSm y hy
      obtain ⟨f1, f2⟩ := hf y y2
      have hne : portSite T i.1 ≠ portSite T (f y) := fun h => y3 (by rw [← f1, ← h]; exact (hVZ i.1 i.2).1)
      have hya : portSite T (f y) ∈ st.curSt.activeSet := by rw [f1]; exact y1
      have hm := F.mass2_res hya f2
      rw [F.edge xa hya hne, f1]
      have v0 : 0 ≤ T.t * (st.curSt.site y).rExact.im * ‖st.fullG (portSite T i.1) y‖ ^ 2 :=
        mul_nonneg (mul_nonneg ht.le (P.hcr_pos.le.trans (F.im y y1))) (sq_nonneg _)
      exact mul_le_mul (mul_le_mul hbu hru hXi.le (hXi.le.trans hbu)) (mul_le_mul_of_nonneg_right (hq.trans hm) v0)
        (mul_nonneg hXi.le v0) (mul_nonneg (hXi.le.trans hbu) (hXi.le.trans hru))
    refine le_trans ?_ (Finset.sum_le_sum hterm)
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    calc (X ^ 4)⁻¹ = X⁻¹ * X⁻¹ * (X⁻¹ * X⁻¹) := by rw [← inv_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow hXi.le) (mul_pos hXi hXi).le
  obtain ⟨d1, d2⟩ := dd_inv (inv_pos.mpr (pow_pos hX0 4)) hdd
  refine ⟨k1, by simpa using k2, d1, fun i j => (d2 i j).trans ?_⟩
  rw [inv_inv]; exact pow_le_pow_X hX (by norm_num)

end State

end

end Anderson3D.GapTrans
