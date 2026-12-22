import Anderson3D.GapTransGreen

/-!
# Transfer stored → exact, 10: record functionals of the two states at one prefix

From close inverses (`GrN`) and close coordinates (`RelD`): the entries of `W`, the defects `U`, the row sums
of `recH` and `recS` are close with fixed powers of `X`.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {X δ A : ℝ}
  {B R : Finset (Torus3D H.L)} {e0 h0 e h : TileExecState P H T}

/-- Masses, and coordinate bounds at the active sites off the box. -/
structure EntC (T : TileConfig P H s l) (X : ℝ) (B : Finset (Torus3D H.L)) (e0 : TileExecState P H T) : Prop where
  wX : X⁻¹ ≤ P.w
  mass0 : ∀ i ∈ e0.curSt.activeSet, X⁻¹ ≤ e0.portMass i
  mass1 : ∀ i ∈ e0.curSt.activeSet, e0.portMass i ≤ 1
  offQ : ∀ i ∈ e0.curSt.activeSet, i ∉ B → ‖e0.sqrtA i‖ ≤ X ^ 22
  offR : ∀ i ∈ e0.curSt.activeSet, i ∉ B → ‖(e0.curSt.site i).rExact‖ ≤ X ^ 14
  offA : ∀ i ∈ e0.curSt.activeSet, i ∉ B → ‖tileSiteA T e0 i‖ ≤ X ^ 35
  offL : ∀ i ∈ e0.curSt.activeSet, i ∉ B → (e0.curSt.site i).kind ≠ .coupled → X⁻¹ ≤ (e0.curSt.site i).ℓ

/-- Everything known at one alarm-free prefix. -/
structure Pre (T : TileConfig P H s l) (X δ : ℝ) (B R : Finset (Torus3D H.L)) (e0 h0 e h : TileExecState P H T) :
    Prop where
  E : EntD T X δ B e0 h0
  Gn : EntG T X δ B R e0 h0
  C : EntC T X B e0
  rel : RelD T X δ B e0 h0 e h
  gr : GrN T X δ B R e0 e h

lemma RelD.act0 (R' : RelD T X δ B e0 h0 e h) {i : Torus3D H.L} (hi : i ∈ e.curSt.activeSet) :
    i ∈ e0.curSt.activeSet := by
  rw [mem_act] at hi ⊢
  exact fun h0' => (R'.kind0 i).elim (fun h1 => hi (h1.trans h0')) hi

lemma RelD.actB (R' : RelD T X δ B e0 h0 e h) {i : Torus3D H.L} (hi : i ∈ h.curSt.activeSet) : i ∈ B := by
  by_contra hB
  exact mem_act.1 hi (R'.off i hB)

lemma RelD.act_iff (R' : RelD T X δ B e0 h0 e h) {i : Torus3D H.L} (hi : i ∈ B) :
    i ∈ h.curSt.activeSet ↔ i ∈ e.curSt.activeSet := by rw [mem_act, mem_act, R'.kind i hi]

lemma siteA_eq (st : TileExecState P H T) (i : Torus3D H.L) : tileSiteA T st i =
    sA ((st.curSt.site i).kind = .coupled) (st.curSt.site i).a (st.curSt.site i).ℓ (st.portMass i * T.t)
      (st.curSt.site i).rExact := rfl

lemma sqrt_t_le : |Real.sqrt T.t| ≤ 1 := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.mpr T.t_le_one

namespace Pre
variable (Q : Pre T X δ B R e0 h0 e h)
include Q

lemma hX : 2 ≤ X := Q.E.hX
lemma hδ : 0 ≤ δ := Q.E.hδ

lemma crdAt {i : Torus3D H.L} (hi : i ∈ B) (ha : i ∈ e.curSt.activeSet) : CrdAt T X δ e h i :=
  Q.rel.crd i hi (mem_act.1 ha)

lemma inR {i : Torus3D H.L} (hi : i ∈ T.K_0 ∨ i ∈ T.Q_0) (ha : i ∈ e.curSt.activeSet) : i ∈ R :=
  Q.Gn.inR i hi (Q.rel.act0 ha)

lemma siteA_near {i : Torus3D H.L} (hi : i ∈ B) (ha : i ∈ e.curSt.activeSet) :
    Nr X δ 35 (tileSiteA T e i) (tileSiteA T h i) := by
  have c := Q.crdAt hi ha
  have hX0 : 0 < X := by linarith [Q.hX]
  rw [siteA_eq, siteA_eq]
  simp only [Q.rel.kind i hi, Q.rel.a i hi, Q.rel.ell i hi, Q.rel.mass i hi]
  exact sA_near Q.hX Q.hδ c.rN c.aB (fun hk => abs_le.mpr ⟨by linarith [c.lB hk, inv_pos.mpr hX0], c.lB' hk⟩) c.τ0 c.τ1

lemma qB {i : Torus3D H.L} (ha : i ∈ e.curSt.activeSet) : ‖e.sqrtA i‖ ≤ X ^ 22 := by
  by_cases hi : i ∈ B
  · exact (Q.crdAt hi ha).qN.1
  · rw [(Q.rel.offE i hi).2.2]; exact Q.C.offQ i (Q.rel.act0 ha) hi

lemma G_near {i j : Torus3D H.L} (hi : i ∈ R) (hj : j ∈ e0.curSt.activeSet) :
    Nr X δ 415 (e.fullG i j) (h.fullG i j) := by
  have := (Q.gr.row i hi).entry j
  rwa [mask_mem hj, mask_mem hj] at this

lemma W_near {i j : Torus3D H.L} (hi : i ∈ R) (hj : j ∈ R) (hia : i ∈ e.curSt.activeSet) (hja : j ∈ e.curSt.activeSet) :
    Nr X δ 462 (tilePhysW T e i j) (tilePhysW T h i j) := by
  have ci := Q.crdAt (Q.Gn.RB hi) hia
  have cj := Q.crdAt (Q.Gn.RB hj) hja
  have h1 := (ci.qN.mul Q.hX Q.hδ (Q.G_near hi (Q.rel.act0 hja))).mul Q.hX Q.hδ cj.qN
  unfold tilePhysW TrialUpdates.physW
  simp only [Q.rel.kind i (Q.Gn.RB hi)]
  refine (h1.sub Q.hX Q.hδ (Nr.ite (fun _ => ci.rN.mono Q.hX Q.hδ (by norm_num)) fun _ => Nr.zero Q.hX Q.hδ _)).mono
    Q.hX Q.hδ (by norm_num)

lemma linv {i : Torus3D H.L} (hi : i ∈ B) (ha : i ∈ e.curSt.activeSet) (hk : (e.curSt.site i).kind ≠ .coupled) :
    Nr X δ 1 (((e.curSt.site i).ℓ : ℂ))⁻¹ (((e.curSt.site i).ℓ : ℂ))⁻¹ := by
  have hX0 : 0 < X := by linarith [Q.hX]
  have c := Q.crdAt hi ha
  have hℓ : 0 < (e.curSt.site i).ℓ := lt_of_lt_of_le (inv_pos.mpr hX0) (c.lB hk)
  have := nr_const Q.hX Q.hδ (a := (e.curSt.site i).ℓ⁻¹) (n := 1) (by
    rw [abs_of_pos (inv_pos.mpr hℓ), pow_one]; exact inv_le_of_inv_le₀ hX0 (c.lB hk))
  push_cast at this; exact this

lemma U_near {i : Torus3D H.L} (hi : i ∈ R) (ha : i ∈ e.curSt.activeSet) :
    Nr X δ 460 (tileDiagU T e i) (tileDiagU T h i) := by
  have hB := Q.Gn.RB hi
  have c := Q.crdAt hB ha
  have hA := Q.siteA_near hB ha
  have hG := Q.G_near hi (Q.rel.act0 ha)
  unfold tileSiteA at hA
  unfold tileDiagU
  rw [Q.rel.kind i hB] at hA ⊢
  by_cases hk : (e.curSt.site i).kind = .coupled
  · simp only [hk, ↓reduceIte] at hA ⊢
    unfold Replay.U_coupled
    exact ((hA.mul Q.hX Q.hδ hG).sub Q.hX Q.hδ (c.rN.mono Q.hX Q.hδ (by norm_num))).mono Q.hX Q.hδ (by norm_num)
  · simp only [hk, ↓reduceIte] at hA ⊢
    unfold Replay.U_aux
    rw [Q.rel.ell i hB] at hA ⊢
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact ((hA.mul Q.hX Q.hδ hG).sub Q.hX Q.hδ
      ((c.rN.mul Q.hX Q.hδ (Q.linv hB ha hk)).mono Q.hX Q.hδ (by norm_num))).mono Q.hX Q.hδ (by norm_num)

lemma U_bdd {i : Torus3D H.L} (ha : i ∈ e.curSt.activeSet) : ‖tileDiagU T e i‖ ≤ X ^ 460 := by
  have hX := Q.hX
  have hδ := Q.hδ
  have hX0 : 0 < X := by linarith
  have ha0 := Q.rel.act0 ha
  have hG := Q.gr.entE i ha0 i ha0
  have key : ‖tileSiteA T e i‖ ≤ X ^ 35 ∧ ‖(e.curSt.site i).rExact‖ ≤ X ^ 14 ∧
      ((e.curSt.site i).kind ≠ .coupled → X⁻¹ ≤ (e.curSt.site i).ℓ) := by
    by_cases hi : i ∈ B
    · have c := Q.crdAt hi ha
      exact ⟨(Q.siteA_near hi ha).1, c.rN.1, c.lB⟩
    · obtain ⟨o1, o2, _⟩ := Q.rel.offE i hi
      refine ⟨?_, ?_, ?_⟩
      · have : tileSiteA T e i = tileSiteA T e0 i := by unfold tileSiteA; rw [o1, o2]
        rw [this]; exact Q.C.offA i ha0 hi
      · rw [o1]; exact Q.C.offR i ha0 hi
      · rw [o1]; exact Q.C.offL i ha0 hi
  obtain ⟨k1, k2, k3⟩ := key
  have m1 := (Nr.refl hX hδ k1).mul hX hδ (Nr.refl hX hδ hG)
  unfold tileSiteA at m1
  unfold tileDiagU
  by_cases hk : (e.curSt.site i).kind = .coupled
  · simp only [hk, ↓reduceIte] at m1 ⊢
    unfold Replay.U_coupled
    exact (m1.sub hX hδ ((Nr.refl hX hδ k2).mono hX hδ (by norm_num))).1.trans (pow_le_pow_X hX (by norm_num))
  · have hℓ : 0 < (e.curSt.site i).ℓ := lt_of_lt_of_le (inv_pos.mpr hX0) (k3 hk)
    have hli : ‖(((e.curSt.site i).ℓ : ℂ))⁻¹‖ ≤ X ^ 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hℓ.le, pow_one]; exact inv_le_of_inv_le₀ hX0 (k3 hk)
    simp only [hk, ↓reduceIte] at m1 ⊢
    unfold Replay.U_aux
    rw [div_eq_mul_inv]
    exact (m1.sub hX hδ (((Nr.refl hX hδ k2).mul hX hδ (Nr.refl hX hδ hli)).mono hX hδ (by norm_num))).1.trans
      (pow_le_pow_X hX (by norm_num))

lemma U_bddh {i : Torus3D H.L} (ha : i ∈ h.curSt.activeSet) : ‖tileDiagU T h i‖ ≤ X ^ 460 := by
  have hX := Q.hX
  have hδ := Q.hδ
  have hi := Q.rel.actB ha
  have hae := (Q.rel.act_iff hi).1 ha
  have ha0 := Q.rel.act0 hae
  have c := Q.crdAt hi hae
  have m1 := (Nr.refl hX hδ (Q.siteA_near hi hae).2.1).mul hX hδ (Nr.refl hX hδ (Q.gr.entH i ha0 i ha0))
  unfold tileSiteA at m1
  unfold tileDiagU
  by_cases hk : (h.curSt.site i).kind = .coupled
  · simp only [hk, ↓reduceIte] at m1 ⊢
    unfold Replay.U_coupled
    exact (m1.sub hX hδ ((Nr.refl hX hδ c.rN.2.1).mono hX hδ (by norm_num))).1.trans (pow_le_pow_X hX (by norm_num))
  · simp only [hk, ↓reduceIte] at m1 ⊢
    unfold Replay.U_aux
    rw [div_eq_mul_inv]
    have m2 := (Nr.refl hX hδ c.rN.2.1).mul hX hδ (Q.linv hi hae (by rw [← Q.rel.kind i hi]; exact hk))
    rw [Q.rel.ell i hi] at m1 ⊢
    exact (m1.sub hX hδ (m2.mono hX hδ (by norm_num))).1.trans (pow_le_pow_X hX (by norm_num))

end Pre

/-! ## Rows of `h = √t W` off the diagonal -/

/-- Off-diagonal row of `h`. -/
def hrow (T : TileConfig P H s l) (st : TileExecState P H T) (i : Torus3D H.L) : Torus3D H.L → ℂ :=
  fun j => if i = j then 0 else tilePhysH T st i j

/-- Its multiplier with respect to the row of the inverse. -/
def hmul (T : TileConfig P H s l) (st : TileExecState P H T) (i j : Torus3D H.L) : ℂ :=
  if i ≠ j ∧ j ∈ st.curSt.activeSet then ((Real.sqrt T.t : ℝ) : ℂ) * (st.sqrtA i * st.sqrtA j) else 0

lemma hrow_eq {st : TileExecState P H T} {act : Finset (Torus3D H.L)} (hsub : st.curSt.activeSet ⊆ act)
    {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) :
    hrow T st i = fun j => mask act (st.fullG i) j * hmul T st i j := by
  funext j
  unfold hrow hmul tilePhysH tilePhysW TrialUpdates.physW
  by_cases hij : i = j
  · simp [hij]
  · by_cases hj : j ∈ st.curSt.activeSet
    · simp only [hij, hi, hj, false_and, and_self, ↓reduceIte, sub_zero, ne_eq, not_false_eq_true, mask_mem (hsub hj)]
      ring
    · simp [hij, hj]

lemma fourth_eq (st : TileExecState P H T) (i : Torus3D H.L) :
    TrialUpdates.rowFourthSumH (tilePhysH T st) i = ∑ j, ‖hrow T st i j‖ ^ 2 * ‖hrow T st i j‖ ^ 2 := by
  unfold TrialUpdates.rowFourthSumH TrialUpdates.offDiagF hrow
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]; ring

/-- Masked squared defects. -/
def uSq (T : TileConfig P H s l) (st : TileExecState P H T) (j : Torus3D H.L) : ℝ :=
  if j ∈ st.curSt.activeSet then ‖tileDiagU T st j‖ ^ 2 else 0

lemma defectS_eq (st : TileExecState P H T) (i : Torus3D H.L) :
    TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i = ∑ j, ‖hrow T st i j‖ ^ 2 * uSq T st j := by
  unfold TrialUpdates.weightedDefectS TrialUpdates.offDiagF hrow uSq
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · by_cases hj : j ∈ st.curSt.activeSet
    · simp only [hij, hj, ↓reduceIte]
    · simp only [hij, hj, ↓reduceIte, tilePhysH, and_false, norm_zero]; ring

namespace Pre
variable (Q : Pre T X δ B R e0 h0 e h)
include Q

lemma hmul_bdd {i : Torus3D H.L} (hia : i ∈ e.curSt.activeSet) (j : Torus3D H.L) : ‖hmul T e i j‖ ≤ X ^ 46 := by
  unfold hmul
  split_ifs with hj
  · exact ((nr_const Q.hX Q.hδ (a := Real.sqrt T.t) (n := 0) (by rw [pow_zero]; exact sqrt_t_le)).mul Q.hX Q.hδ
      ((Nr.refl Q.hX Q.hδ (Q.qB hia)).mul Q.hX Q.hδ (Nr.refl Q.hX Q.hδ (Q.qB hj.2)))).1
  · rw [norm_zero]; linarith [one_le_pow_X Q.hX 46]

lemma hmul_near {i j : Torus3D H.L} (hi : i ∈ R) (hia : i ∈ e.curSt.activeSet) (hj : j ∈ B) :
    Nr X δ 46 (hmul T e i j) (hmul T h i j) := by
  unfold hmul
  simp only [Q.rel.act_iff hj]
  refine Nr.ite (fun hja => ?_) fun _ => Nr.zero Q.hX Q.hδ _
  exact (nr_const Q.hX Q.hδ (a := Real.sqrt T.t) (n := 0) (by rw [pow_zero]; exact sqrt_t_le)).mul Q.hX Q.hδ
    ((Q.crdAt (Q.Gn.RB hi) hia).qN.mul Q.hX Q.hδ (Q.crdAt hj hja.2).qN)

lemma act0h : h.curSt.activeSet ⊆ e0.curSt.activeSet := fun _ hj =>
  Q.rel.act0 ((Q.rel.act_iff (Q.rel.actB hj)).1 hj)

lemma hrow_near {i : Torus3D H.L} (hi : i ∈ R) (hia : i ∈ e.curSt.activeSet) :
    RowNr X δ 462 (hrow T e i) (hrow T h i) := by
  rw [hrow_eq (fun _ hj => Q.rel.act0 hj) hia, hrow_eq Q.act0h ((Q.rel.act_iff (Q.Gn.RB hi)).2 hia)]
  have hB : ∀ j, mask e0.curSt.activeSet (h.fullG i) j ≠ 0 → j ∈ B := fun j hj => by
    by_contra hB
    apply hj
    unfold mask
    rw [Q.gr.boxZ i j hB, ite_self]
  exact (Q.gr.row i hi).mulw Q.hX Q.hδ (Q.hmul_bdd hia) (fun j hj => (Q.hmul_near hi hia (hB j hj)).2.1)
    fun j hj => (Q.hmul_near hi hia (hB j hj)).2.2

/-- Fourth sums are close. -/
theorem H_near {i : Torus3D H.L} (hi : i ∈ R) (hia : i ∈ e.curSt.activeSet) :
    |TrialUpdates.rowFourthSumH (tilePhysH T e) i - TrialUpdates.rowFourthSumH (tilePhysH T h) i| ≤ X ^ 1852 * δ := by
  rw [fourth_eq, fourth_eq]
  have hr := Q.hrow_near hi hia
  have hq : ∀ j, Nr X δ 925 (‖hrow T e i j‖ ^ 2) (‖hrow T h i j‖ ^ 2) := fun j =>
    ((hr.entry j).norm).sq Q.hX Q.hδ
  refine (hr.wsum (a := 925) Finset.univ Q.hX Q.hδ (fun j => (hq j).1) (fun j => (hq j).2.1)
    (fun j _ _ => (hq j).2.2) (by
      rw [Finset.sdiff_self, Finset.sum_empty]; have := Q.hδ; positivity)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_X Q.hX (by norm_num)) Q.hδ)

lemma uSq_near {j : Torus3D H.L} (hj : j ∈ R) : Nr X δ 921 (uSq T e j) (uSq T h j) := by
  unfold uSq
  simp only [Q.rel.act_iff (Q.Gn.RB hj)]
  exact Nr.ite (fun ha => ((Q.U_near hj ha).norm).sq Q.hX Q.hδ) fun _ => Nr.zero Q.hX Q.hδ _

/-- Weighted defects are close. -/
theorem S_near {i : Torus3D H.L} (hi : i ∈ T.K_0 ∨ i ∈ T.Q_0) (hia : i ∈ e.curSt.activeSet) :
    |TrialUpdates.weightedDefectS (tilePhysH T e) (tileDiagU T e) i -
      TrialUpdates.weightedDefectS (tilePhysH T h) (tileDiagU T h) i| ≤ X ^ 1848 * δ := by
  have hX := Q.hX
  have hδ := Q.hδ
  have hR := Q.inR hi hia
  rw [defectS_eq, defectS_eq]
  have sqb : ∀ {x : ℝ}, 0 ≤ x → x ≤ X ^ 460 → |x ^ 2| ≤ X ^ 921 := fun {x} h0 hx => by
    have := ((Nr.refl (δ := δ) hX hδ (a := x) (n := 460) (by rw [Real.norm_of_nonneg h0]; exact hx)).sq hX hδ).1
    exact this
  have h0X : |(0 : ℝ)| ≤ X ^ 921 := by rw [abs_zero]; linarith [one_le_pow_X hX 921]
  refine ((Q.hrow_near hR hia).wsum (a := 921) R hX hδ (fun j => ?_) (fun j => ?_)
    (fun j hj _ => (Q.uSq_near hj).2.2) ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_X hX (by norm_num)) hδ)
  · unfold uSq; split_ifs with hj
    · exact sqb (norm_nonneg _) (Q.U_bdd hj)
    · exact h0X
  · unfold uSq; split_ifs with hj
    · exact sqb (norm_nonneg _) (Q.U_bddh hj)
    · exact h0X
  · have hah : i ∈ h.curSt.activeSet := (Q.rel.act_iff (Q.Gn.RB hR)).2 hia
    rw [hrow_eq Q.act0h hah]
    have ht := Q.gr.tail i hi (Q.rel.act0 hia)
    have hpt : ∀ j ∈ Finset.univ \ R, ‖mask e0.curSt.activeSet (h.fullG i) j * hmul T h i j‖ ^ 2 ≤
        (X ^ 46) ^ 2 * ‖mask (e0.curSt.activeSet \ R) (h.fullG i) j‖ ^ 2 := by
      intro j hj
      have hjR := (Finset.mem_sdiff.mp hj).2
      have e1 : mask (e0.curSt.activeSet \ R) (h.fullG i) j = mask e0.curSt.activeSet (h.fullG i) j := by
        unfold mask; simp only [Finset.mem_sdiff, hjR, not_false_eq_true, and_true]
      rw [e1, norm_mul, mul_pow, mul_comm]
      by_cases hz : mask e0.curSt.activeSet (h.fullG i) j = 0
      · rw [hz]; simp
      · have hB : j ∈ B := by
          by_contra hB
          apply hz; unfold mask; rw [Q.gr.boxZ i j hB, ite_self]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (Q.hmul_near hR hia hB).2.1 2) (sq_nonneg _)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have h2 : ∑ j ∈ Finset.univ \ R, ‖mask (e0.curSt.activeSet \ R) (h.fullG i) j‖ ^ 2 ≤ (X ^ 217 * δ) ^ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans ?_
      have : ∑ j, ‖mask (e0.curSt.activeSet \ R) (h.fullG i) j‖ ^ 2 =
        Traces.vecNorm (mask (e0.curSt.activeSet \ R) (h.fullG i)) ^ 2 := (Traces.vecNorm_sq _).symm
      rw [this]; exact pow_le_pow_left₀ (Traces.vecNorm_nonneg _) ht 2
    have hδ1 := δ_le1 hX hδ Q.E.hs
    calc (X ^ 46) ^ 2 * _ ≤ (X ^ 46) ^ 2 * (X ^ 217 * δ) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = X ^ 526 * (δ * δ) := by ring
      _ ≤ X ^ 526 * δ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ hδ1) (by linarith [one_le_pow_X hX 526])
      _ ≤ (X ^ 462) ^ 2 * δ := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (pow_le_pow_X hX (by norm_num)) hδ

end Pre

end

end Anderson3D.GapTrans
