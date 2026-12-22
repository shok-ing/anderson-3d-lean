import Anderson3D.GapTransAna

/-!
# Transfer stored → exact, 11: the two form records of one step

`J_near`, `L_near`: the increments of `recJ` and `recL` of the two runs are close, provided the deleted
blocks `1 - K_VV` and `D_VV` of the EXACT run are invertible with polynomially bounded inverse.  Nothing
about the Gram matrix is used except a polynomial bound on its inverse square root.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open AndersonTools

noncomputable section

/-! ## Inverses -/

section Inv
variable {ι : Type*} [Fintype ι]

lemma opNormLe_of_entryN {A : Matrix ι ι ℂ} {N η : ℝ} (hη : 0 ≤ η) (hN : (Fintype.card ι : ℝ) ≤ N)
    (h : ∀ i j, ‖A i j‖ ≤ η) : Traces.OpNormLe A (N * η) := by
  have hN0 : 0 ≤ N := (Nat.cast_nonneg _).trans hN
  refine Traces.opNormLe_mono (Traces.opNormLe_hsNorm A) (Real.sqrt_le_iff.mpr ⟨mul_nonneg hN0 hη, ?_⟩)
  unfold Traces.hsNormSq
  calc ∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ ∑ _i : ι, ∑ _j : ι, η ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
    _ = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * η ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ N * (N * η ^ 2) := mul_le_mul hN (mul_le_mul_of_nonneg_right hN (sq_nonneg _)) (by positivity) hN0
    _ = (N * η) ^ 2 := by ring

variable [DecidableEq ι]

/-- Neumann comparison of inverses, with free constants. -/
theorem inv_pert {A B : Matrix ι ι ℂ} {K N η : ℝ} (hη : 0 ≤ η) (hN : (Fintype.card ι : ℝ) ≤ N)
    (hA : IsUnit A.det) (hK : Traces.OpNormLe A⁻¹ K) (hAB : ∀ i j, ‖A i j - B i j‖ ≤ η)
    (hs : 2 * (K * (N * η)) ≤ 1) :
    IsUnit B.det ∧ Traces.OpNormLe B⁻¹ (2 * K) ∧ ∀ i j, ‖A⁻¹ i j - B⁻¹ i j‖ ≤ K * (N * η) * (2 * K) := by
  have hK0 := hK.1
  have hE : Traces.OpNormLe (A - B) (N * η) := opNormLe_of_entryN hη hN fun i j => hAB i j
  have hlow : ∀ v, Traces.vecNorm v ≤ 2 * K * Traces.vecNorm (B *ᵥ v) := fun v => by
    have e1 : A⁻¹ *ᵥ (A *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
    have e2 := hK.2 (A *ᵥ v)
    rw [e1] at e2
    have e3 : A *ᵥ v = (A - B) *ᵥ v + B *ᵥ v := by rw [← Matrix.add_mulVec]; congr 1; abel
    have e4 : Traces.vecNorm (A *ᵥ v) ≤ N * η * Traces.vecNorm v + Traces.vecNorm (B *ᵥ v) := by
      rw [e3]; exact (Traces.vecNorm_add_le _ _).trans (add_le_add (hE.2 v) le_rfl)
    have e5 := mul_le_mul_of_nonneg_left e4 hK0
    nlinarith [mul_le_mul_of_nonneg_right hs (Traces.vecNorm_nonneg v)]
  have hinj : Function.Injective B.mulVec := by
    intro v w hvw
    have h0 : B *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hvw
    have h1 := hlow (v - w)
    rw [h0, Traces.vecNorm_zero, mul_zero] at h1
    refine sub_eq_zero.mp (funext fun j => norm_le_zero_iff.mp ((norm_le_vecNorm (v - w) j).trans h1))
  have hB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  have hBK : Traces.OpNormLe B⁻¹ (2 * K) := ⟨by linarith, fun v => by
    have := hlow (B⁻¹ *ᵥ v)
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec] at this⟩
  refine ⟨hB, hBK, fun i j => ?_⟩
  have he : A⁻¹ - B⁻¹ = -(A⁻¹ * (A - B) * B⁻¹) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul A hA, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv B hB, Matrix.mul_one, neg_sub]
  have h1 := Traces.opNormLe_neg (Traces.opNormLe_mul (Traces.opNormLe_mul hK hE) hBK)
  rw [← he] at h1
  exact SweepReset.entry_norm_le_opNorm h1 i j

/-- Complexification of a real matrix. -/
abbrev cpx (D : Matrix ι ι ℝ) : Matrix ι ι ℂ := D.map ((↑) : ℝ → ℂ)

omit [Fintype ι] in
lemma cpx_one : cpx (1 : Matrix ι ι ℝ) = 1 := Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

omit [DecidableEq ι] in
lemma cpx_mul (D E : Matrix ι ι ℝ) : cpx (D * E) = cpx D * cpx E := by
  ext i j; simp [cpx, Matrix.mul_apply]

lemma cpx_det (D : Matrix ι ι ℝ) : (cpx D).det = ((D.det : ℝ) : ℂ) :=
  (RingHom.map_det Complex.ofRealHom D).symm

lemma cpx_unit (D : Matrix ι ι ℝ) : IsUnit (cpx D).det ↔ IsUnit D.det := by
  rw [cpx_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero, Complex.ofReal_ne_zero]

lemma cpx_inv {D : Matrix ι ι ℝ} (h : IsUnit D.det) : (cpx D)⁻¹ = cpx D⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← cpx_mul, Matrix.mul_nonsing_inv D h, cpx_one])

/-- Real version, with an entrywise bound of the inverse. -/
theorem inv_pert_real {A B : Matrix ι ι ℝ} {K N η : ℝ} (hη : 0 ≤ η) (hK0 : 0 ≤ K)
    (hN : (Fintype.card ι : ℝ) ≤ N) (hA : IsUnit A.det) (hK : ∀ i j, |A⁻¹ i j| ≤ K)
    (hAB : ∀ i j, |A i j - B i j| ≤ η) (hs : 2 * (N * K * (N * η)) ≤ 1) :
    ∀ i j, |B⁻¹ i j| ≤ 2 * (N * K) ∧ |A⁻¹ i j - B⁻¹ i j| ≤ N * K * (N * η) * (2 * (N * K)) := by
  have hKc : Traces.OpNormLe (cpx A)⁻¹ (N * K) := by
    rw [cpx_inv hA]
    refine opNormLe_of_entryN hK0 hN fun i j => ?_
    change ‖((A⁻¹ i j : ℝ) : ℂ)‖ ≤ K
    rw [Complex.norm_real]; exact hK i j
  obtain ⟨u, k, d⟩ := inv_pert (B := cpx B) hη hN ((cpx_unit A).2 hA) hKc (fun i j => by
    change ‖((A i j : ℝ) : ℂ) - ((B i j : ℝ) : ℂ)‖ ≤ η
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact hAB i j) hs
  have hB := (cpx_unit B).1 u
  rw [cpx_inv hB] at k
  rw [cpx_inv hA, cpx_inv hB] at d
  intro i j
  constructor
  · have := SweepReset.entry_norm_le_opNorm k i j
    change ‖((B⁻¹ i j : ℝ) : ℂ)‖ ≤ _ at this
    rwa [Complex.norm_real] at this
  · have := d i j
    change ‖((A⁻¹ i j : ℝ) : ℂ) - ((B⁻¹ i j : ℝ) : ℂ)‖ ≤ _ at this
    rwa [← Complex.ofReal_sub, Complex.norm_real] at this

/-- **Row diagonal dominance** bounds the inverse entrywise. -/
theorem dd_inv {D : Matrix ι ι ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hd : ∀ u, κ ≤ D u u - ∑ v ∈ Finset.univ.erase u, |D u v|) :
    IsUnit D.det ∧ ∀ i j, |D⁻¹ i j| ≤ κ⁻¹ := by
  have low : ∀ (x : ι → ℝ) (C : ℝ), (∀ u, |(D *ᵥ x) u| ≤ C) → ∀ u, κ * |x u| ≤ C := by
    intro x C hC u
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) ⟨u, Finset.mem_univ u⟩
    have h1 : (D *ᵥ x) m = D m m * x m + ∑ v ∈ Finset.univ.erase m, D m v * x v := by
      change ∑ v, D m v * x v = _
      rw [← Finset.add_sum_erase Finset.univ (fun v => D m v * x v) (Finset.mem_univ m)]
    have h2 : |∑ v ∈ Finset.univ.erase m, D m v * x v| ≤ (∑ v ∈ Finset.univ.erase m, |D m v|) * |x m| := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hm v (Finset.mem_univ v)) (abs_nonneg _)
    have hS : 0 ≤ ∑ v ∈ Finset.univ.erase m, |D m v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hD : 0 ≤ D m m := by linarith [hd m]
    have h3 : D m m * |x m| ≤ |(D *ᵥ x) m| + |∑ v ∈ Finset.univ.erase m, D m v * x v| := by
      have h30 : D m m * |x m| = |D m m * x m| := by rw [abs_mul, abs_of_nonneg hD]
      calc D m m * |x m| = |D m m * x m| := h30
        _ = |(D *ᵥ x) m - ∑ v ∈ Finset.univ.erase m, D m v * x v| := by rw [h1]; congr 1; ring
        _ ≤ _ := abs_sub _ _
    have h4 := mul_le_mul_of_nonneg_right (hd m) (abs_nonneg (x m))
    have h5 := mul_le_mul_of_nonneg_left (hm u (Finset.mem_univ u)) hκ.le
    linarith [hC m]
  have hinj : Function.Injective D.mulVec := by
    intro v w hvw
    have h0 : D *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hvw
    refine sub_eq_zero.mp (funext fun j => ?_)
    have := low (v - w) 0 (fun u => by rw [h0]; simp) j
    have h2 : |(v - w) j| ≤ 0 := by
      by_contra hc
      push Not at hc
      linarith [mul_pos hκ hc]
    exact abs_nonpos_iff.mp h2
  have hu : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  refine ⟨hu, fun i j => ?_⟩
  have h1 : D *ᵥ (fun k => D⁻¹ k j) = fun k => (1 : Matrix ι ι ℝ) k j := by
    funext k
    rw [← Matrix.mul_nonsing_inv D hu]; rfl
  have := low (fun k => D⁻¹ k j) 1 (fun u => by
    rw [h1]
    change |(1 : Matrix ι ι ℝ) u j| ≤ 1
    rw [Matrix.one_apply]; split_ifs <;> simp) i
  exact ((le_div_iff₀ hκ).2 (by linarith)).trans_eq (one_div κ)

end Inv

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {X δ A : ℝ}
  {B R : Finset (Torus3D H.L)} {e0 h0 e h e' h' : TileExecState P H T}

lemma portSite_Q0 (a : PortIdx T) : portSite T a ∈ T.Q_0 := by
  unfold portSite
  cases finSumFinEquiv.symm a with
  | inl i => exact (T.Q_0.equivFin.symm i).2
  | inr i => exact (T.Q_0.equivFin.symm i).2

/-- Edge weights `P_a P_b F_ab`. -/
def edgeW (T : TileConfig P H s l) (st : TileExecState P H T) (a b : PortIdx T) : ℝ :=
  tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b

/-- Deleted block of the form matrix. -/
def dVV (T : TileConfig P H s l) (st : TileExecState P H T) (V : Finset (PortIdx T)) :
    Matrix {a // a ∈ V} {a // a ∈ V} ℝ := fun u v => TrialUpdates.graphLaplacian (edgeW T st) u.1 v.1

/-- Deleted block of `K`. -/
def kV0 (T : TileConfig P H s l) (st : TileExecState P H T) (V : Finset (PortIdx T)) :
    Matrix {a // a ∈ V} {a // a ∈ V} ℂ := fun u v => TrialUpdates.entryK (tilePortT T st) u.1 v.1

/-- Deleted block of `1 - K`. -/
def kVV (T : TileConfig P H s l) (st : TileExecState P H T) (V : Finset (PortIdx T)) :
    Matrix {a // a ∈ V} {a // a ∈ V} ℂ := 1 - kV0 T st V

lemma kVV_apply (st : TileExecState P H T) (V : Finset (PortIdx T)) (u v : {a // a ∈ V}) :
    kVV T st V u v = (1 : Matrix {a // a ∈ V} {a // a ∈ V} ℂ) u v - TrialUpdates.entryK (tilePortT T st) u.1 v.1 := rfl

/-- One entry of the `recJ` increment. -/
def jEnt (T : TileConfig P H s l) (st st' : TileExecState P H T) (V : Finset (PortIdx T))
    (Ki : Matrix {a // a ∈ V} {a // a ∈ V} ℂ) (a b : PortIdx T) : ℂ :=
  if 0 < tilePortMass2 T st' a ∧ 0 < tilePortMass2 T st' b ∧ a ∉ V ∧ b ∉ V then
    (TrialUpdates.entryK (tilePortT T st') a b - TrialUpdates.entryK (tilePortT T st) a b) -
      ∑ u : {v // v ∈ V}, ∑ v : {v // v ∈ V}, TrialUpdates.entryK (tilePortT T st) a u.1 * Ki u v *
        TrialUpdates.entryK (tilePortT T st) v.1 b else 0

lemma jEnt_eq (st st' : TileExecState P H T) (V : Finset (PortIdx T)) (a b : PortIdx T) :
    localJIncrement T st st' V a b = jEnt T st st' V (kVV T st V)⁻¹ a b := rfl

namespace Pre
variable (Q : Pre T X δ B R e0 h0 e h)
include Q

lemma mass2_eq (p : PortIdx T) : tilePortMass2 T h p = tilePortMass2 T e p :=
  Q.rel.mass2 (Q.Gn.QB (portSite_Q0 p))

lemma mass_live {i : Torus3D H.L} (ha : i ∈ e.curSt.activeSet) : X⁻¹ ≤ e.portMass i ∧ e.portMass i ≤ 1 := by
  rcases Q.rel.massP i (mem_act.1 ha) with h1 | h1
  · rw [h1]; exact ⟨Q.C.mass0 i (Q.rel.act0 ha), Q.C.mass1 i (Q.rel.act0 ha)⟩
  · rw [h1]
    refine ⟨?_, P.hq_lt1.le⟩
    have : X⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) Q.hX
    linarith [P.hq_lo]

lemma mass2_bd (p : PortIdx T) : 0 ≤ tilePortMass2 T e p ∧ tilePortMass2 T e p ≤ 1 := by
  have hX0 : 0 < X⁻¹ := inv_pos.mpr (by linarith [Q.hX])
  unfold tilePortMass2
  by_cases h1 : portSite T p ∈ e.curSt.activeSet
  · have hm := Q.mass_live h1
    simp only [h1, not_true_eq_false, ↓reduceIte]
    split_ifs
    · exact ⟨P.hw_pos.le, by linarith [P.hw_lt_quarter]⟩
    · exact ⟨P.hq0.le, P.hq_lt1.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨by linarith [hm.1], hm.2⟩
  · simp only [h1, not_false_eq_true, ↓reduceIte]; exact ⟨le_rfl, zero_le_one⟩

lemma h_near {i j : Torus3D H.L} (hi : i ∈ T.Q_0) (hj : j ∈ T.Q_0) :
    Nr X δ 463 (tilePhysH T e i j) (tilePhysH T h i j) := by
  unfold tilePhysH
  simp only [Q.rel.act_iff (Q.Gn.QB hi), Q.rel.act_iff (Q.Gn.QB hj)]
  refine Nr.ite (fun ha => ?_) fun _ => Nr.zero Q.hX Q.hδ _
  exact (nr_const Q.hX Q.hδ (a := Real.sqrt T.t) (n := 0) (by rw [pow_zero]; exact sqrt_t_le)).mul Q.hX Q.hδ
    (Q.W_near (Q.inR (Or.inr hi) ha.1) (Q.inR (Or.inr hj) ha.2) ha.1 ha.2)

lemma T_near (a b : PortIdx T) : Nr X δ 464 (tilePortT T e a b) (tilePortT T h a b) := by
  unfold tilePortT TrialUpdates.portT
  rw [Q.mass2_eq a, Q.mass2_eq b]
  have hq : ∀ p, 0 ≤ TrialUpdates.qrt (tilePortMass2 T e p) ∧ TrialUpdates.qrt (tilePortMass2 T e p) ≤ 1 := fun p =>
    ⟨TrialUpdates.qrt_nonneg _, Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr (Q.mass2_bd p).2)⟩
  refine (nr_const Q.hX Q.hδ (n := 0) ?_).mul Q.hX Q.hδ (Q.h_near (portSite_Q0 a) (portSite_Q0 b))
  rw [pow_zero, abs_of_nonneg (mul_nonneg (hq a).1 (hq b).1)]
  exact (mul_le_mul (hq a).2 (hq b).2 (hq b).1 zero_le_one).trans (by norm_num)

lemma K_near (a b : PortIdx T) :
    Nr X δ 929 (TrialUpdates.entryK (tilePortT T e) a b) (TrialUpdates.entryK (tilePortT T h) a b) :=
  (Q.T_near a b).sq Q.hX Q.hδ

lemma F_near (a b : PortIdx T) :
    Nr X δ 929 (TrialUpdates.entryF (tilePortT T e) a b) (TrialUpdates.entryF (tilePortT T h) a b) :=
  ((Q.T_near a b).norm).sq Q.hX Q.hδ

lemma P_near (a : PortIdx T) : Nr X δ 59 (tilePortP T e a) (tilePortP T h a) := by
  have hB := Q.Gn.QB (portSite_Q0 a)
  unfold tilePortP TrialUpdates.portP
  rw [Q.mass2_eq a]
  by_cases ha : portSite T a ∈ e.curSt.activeSet
  · have c := Q.crdAt hB ha
    have hA := (Q.siteA_near hB ha).norm
    have hX0 : 0 < X := by linarith [Q.hX]
    have low : ∀ {q z : ℂ}, q * q = z → (X ^ 2)⁻¹ ≤ ‖q‖ → (X ^ 4)⁻¹ ≤ ‖‖z‖‖ := fun {q z} hz hq => by
      rw [norm_norm, ← hz, norm_mul]
      calc (X ^ 4)⁻¹ = (X ^ 2)⁻¹ * (X ^ 2)⁻¹ := by rw [← mul_inv, ← pow_add]
        _ ≤ _ := mul_le_mul hq hq (by positivity) (norm_nonneg _)
    have sqH : h.sqrtA (portSite T a) * h.sqrtA (portSite T a) = tileSiteA T h (portSite T a) := by
      rw [c.sqH, siteA_eq]
      simp only [Q.rel.kind _ hB, Q.rel.a _ hB, Q.rel.ell _ hB, Q.rel.mass _ hB]
    have hi := hA.inv Q.hX Q.hδ (low c.sqE c.qlE) (low sqH c.qlH)
    unfold TrialUpdates.pSite
    dsimp only
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hs : Nr X δ 0 (Real.sqrt (tilePortMass2 T e a)) (Real.sqrt (tilePortMass2 T e a)) :=
      Nr.refl Q.hX Q.hδ (by
        rw [pow_zero, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.mpr (Q.mass2_bd a).2)
    exact hs.mul Q.hX Q.hδ (c.rN.im.mul Q.hX Q.hδ hi)
  · have h0 : tilePortMass2 T e a = 0 := by unfold tilePortMass2; simp only [ha, not_false_eq_true, ↓reduceIte]
    rw [h0, Real.sqrt_zero, zero_mul, zero_mul]; exact Nr.zero Q.hX Q.hδ _

lemma w_near (a b : PortIdx T) : Nr X δ 1049 (edgeW T e a b) (edgeW T h a b) :=
  ((Q.P_near a).mul Q.hX Q.hδ (Q.P_near b)).mul Q.hX Q.hδ (Q.F_near a b)

lemma cardP : ((Finset.univ : Finset (PortIdx T)).card : ℝ) ≤ X ^ 42 := by
  rw [Finset.card_univ, Fintype.card_fin]
  push_cast
  have h1 : 2 * X ^ 41 ≤ X ^ 42 := two_mul_pow_le Q.hX 41
  linarith [Q.Gn.cardQ]

lemma cardV (V : Finset (PortIdx T)) : (Fintype.card {a // a ∈ V} : ℝ) ≤ X ^ 42 := by
  rw [Fintype.card_coe]
  refine le_trans ?_ Q.cardP
  exact_mod_cast Finset.card_le_card (Finset.subset_univ V)

lemma cardV' (V : Finset (PortIdx T)) : ((Finset.univ : Finset {a // a ∈ V}).card : ℝ) ≤ X ^ 42 := by
  rw [Finset.card_univ]; exact Q.cardV V

end Pre

lemma lap_near {ι : Type*} [Fintype ι] [DecidableEq ι] {w w' : ι → ι → ℝ} {n c : ℕ} (hX : 2 ≤ X) (hδ : 0 ≤ δ)
    (hc : ((Finset.univ : Finset ι).card : ℝ) ≤ X ^ c) (h : ∀ a b, Nr X δ n (w a b) (w' a b)) (a b : ι) :
    Nr X δ (c + n) (TrialUpdates.graphLaplacian w a b) (TrialUpdates.graphLaplacian w' a b) := by
  unfold TrialUpdates.graphLaplacian
  refine Nr.ite (fun _ => ?_) fun _ => ((h a b).neg).mono hX hδ (by omega)
  exact Nr.sum _ hX hδ hc fun u _ => Nr.ite (fun _ => Nr.zero hX hδ _) fun _ => h a u

/-- **`recJ` increment.** -/
theorem J_near (Q : Pre T X δ B R e0 h0 e h) (Q' : Pre T X δ B R e0 h0 e' h') (V : Finset (PortIdx T))
    (hV : IsUnit (kVV T e V).det ∧ Traces.OpNormLe (kVV T e V)⁻¹ 2) :
    ‖localJIncrement T e e' V - localJIncrement T h h' V‖ ≤ X ^ 2970 * δ := by
  have hX := Q.hX
  have hδ := Q.hδ
  have hη : 0 ≤ X ^ 929 * δ := mul_nonneg (by linarith [one_le_pow_X hX 929]) hδ
  have hsm : 2 * (2 * (X ^ 42 * (X ^ 929 * δ))) ≤ 1 := by
    have h1 := (small_of hX hδ Q.E.hs (n := 971) (m := 2) (by norm_num)).trans (half_ge_inv hX)
    rw [show X ^ 42 * (X ^ 929 * δ) = X ^ 971 * δ by rw [← mul_assoc, ← pow_add]]; linarith
  obtain ⟨u, k, d⟩ := inv_pert (B := kVV T h V) hη (Q.cardV V) hV.1 hV.2 (fun i j => by
    rw [kVV_apply, kVV_apply, sub_sub_sub_cancel_left, norm_sub_rev]
    exact (Q.K_near i.1 j.1).2.2) hsm
  have iN : ∀ i j, Nr X δ 975 ((kVV T e V)⁻¹ i j) ((kVV T h V)⁻¹ i j) := fun i j => by
    have h4 : (4 : ℝ) ≤ X ^ 975 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ X ^ 2 := pow_le_pow_left₀ (by norm_num) hX 2
        _ ≤ _ := pow_le_pow_X hX (by norm_num)
    refine ⟨(SweepReset.entry_norm_le_opNorm hV.2 i j).trans (by linarith),
      (SweepReset.entry_norm_le_opNorm k i j).trans (by linarith), (d i j).trans ?_⟩
    have h8 : (8 : ℝ) ≤ X ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
    have h9 : 0 ≤ X ^ 971 * δ := mul_nonneg (by linarith [one_le_pow_X hX 971]) hδ
    calc 2 * (X ^ 42 * (X ^ 929 * δ)) * (2 * 2) = 8 * (X ^ 971 * δ) := by
          rw [show X ^ 971 = X ^ 42 * X ^ 929 by rw [← pow_add]]; ring
      _ ≤ X ^ 3 * (X ^ 971 * δ) := mul_le_mul_of_nonneg_right h8 h9
      _ = X ^ 974 * δ := by rw [← mul_assoc, ← pow_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_X hX (by norm_num)) hδ
  have key : ∀ a b, Nr X δ 2920 (localJIncrement T e e' V a b) (localJIncrement T h h' V a b) := by
    intro a b
    rw [jEnt_eq, jEnt_eq]
    unfold jEnt
    rw [Q'.mass2_eq a, Q'.mass2_eq b]
    refine Nr.ite (fun _ => ?_) fun _ => Nr.zero hX hδ _
    have h1 := (Q'.K_near a b).sub hX hδ (Q.K_near a b)
    have h2 := Nr.sum Finset.univ hX hδ (Q.cardV' V) fun u _ => Nr.sum Finset.univ hX hδ (Q.cardV' V) fun v _ =>
      ((Q.K_near a u.1).mul hX hδ (iN u v)).mul hX hδ (Q.K_near v.1 b)
    exact ((h1.mono hX hδ (by norm_num)).sub hX hδ h2).mono hX hδ (by norm_num)
  have hop : Traces.OpNormLe (localJIncrement T e e' V - localJIncrement T h h' V) (X ^ 42 * (X ^ 2920 * δ)) :=
    opNormLe_of_entryN (mul_nonneg (by linarith [one_le_pow_X hX 2920]) hδ)
      (by rw [← Finset.card_univ]; exact Q.cardP) fun a b => (key a b).2.2
  refine ((opNormLe_iff_l2_opNorm_le _ hop.1).1 hop).trans ?_
  rw [← mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_X hX (by norm_num)) hδ

/-- Raw Laplacian increment. -/
def lapRaw (T : TileConfig P H s l) (st st' : TileExecState P H T) (V : Finset (PortIdx T)) (a b : PortIdx T) : ℝ :=
  let w1 : PortIdx T → PortIdx T → ℝ := fun a b =>
    if 0 < tilePortMass2 T st' a ∧ 0 < tilePortMass2 T st' b ∧ a ∉ V ∧ b ∉ V then edgeW T st' a b else 0
  TrialUpdates.graphLaplacian (fun a b =>
    if 0 < tilePortMass2 T st' a ∧ 0 < tilePortMass2 T st' b ∧ a ∉ V ∧ b ∉ V then
      w1 a b - edgeW T st a b - ∑ u : {v // v ∈ V}, ∑ v : {v // v ∈ V},
        edgeW T st a u.1 * (dVV T st V)⁻¹ u v * edgeW T st v.1 b
    else 0) a b

lemma lapRaw_near (Q : Pre T X δ B R e0 h0 e h) (Q' : Pre T X δ B R e0 h0 e' h') (V : Finset (PortIdx T))
    (hV : IsUnit (dVV T e V).det ∧ ∀ i j, |(dVV T e V)⁻¹ i j| ≤ X ^ 20) (a b : PortIdx T) :
    Nr X δ 3500 (lapRaw T e e' V a b) (lapRaw T h h' V a b) := by
  have hX := Q.hX
  have hδ := Q.hδ
  have hη : 0 ≤ X ^ 1091 * δ := mul_nonneg (by linarith [one_le_pow_X hX 1091]) hδ
  have e1 : X ^ 42 * X ^ 20 * (X ^ 42 * (X ^ 1091 * δ)) = X ^ 1195 * δ := by
    rw [← pow_add, ← mul_assoc (X ^ 42), ← pow_add, ← mul_assoc, ← pow_add]
  have hsm : 2 * (X ^ 42 * X ^ 20 * (X ^ 42 * (X ^ 1091 * δ))) ≤ 1 := by
    have h1 := (small_of hX hδ Q.E.hs (n := 1195) (m := 2) (by norm_num)).trans (half_ge_inv hX)
    rw [e1]; linarith
  have d := inv_pert_real (B := dVV T h V) hη (by linarith [one_le_pow_X hX 20]) (Q.cardV V) hV.1 hV.2
    (fun i j => (lap_near hX hδ Q.cardP (fun a b => Q.w_near a b) i.1 j.1).2.2) hsm
  have iN : ∀ i j, Nr X δ 1258 ((dVV T e V)⁻¹ i j) ((dVV T h V)⁻¹ i j) := fun i j => by
    have h62 := two_mul_pow_le hX 62
    refine ⟨(hV.2 i j).trans (pow_le_pow_X hX (by norm_num)), (d i j).1.trans ?_, (d i j).2.trans ?_⟩
    · rw [← pow_add]; exact h62.trans (pow_le_pow_X hX (by norm_num))
    · rw [e1, ← pow_add]
      calc X ^ 1195 * δ * (2 * X ^ (42 + 20)) ≤ X ^ 1195 * δ * X ^ 63 :=
            mul_le_mul_of_nonneg_left h62 (mul_nonneg (by linarith [one_le_pow_X hX 1195]) hδ)
        _ = X ^ 1258 * δ := by rw [show X ^ 1258 = X ^ 1195 * X ^ 63 by rw [← pow_add]]; ring
  unfold lapRaw
  refine (lap_near hX hδ Q.cardP (n := 3450) (fun a b => ?_) a b).mono hX hδ (by norm_num)
  dsimp only
  rw [Q'.mass2_eq a, Q'.mass2_eq b]
  refine Nr.ite (fun hc => ?_) fun _ => Nr.zero hX hδ _
  rw [ite_eq_left hc, ite_eq_left hc]
  have h1 := (Q'.w_near a b).sub hX hδ (Q.w_near a b)
  have h2 := Nr.sum Finset.univ hX hδ (Q.cardV' V) fun u _ => Nr.sum Finset.univ hX hδ (Q.cardV' V) fun v _ =>
    ((Q.w_near a u.1).mul hX hδ (iN u v)).mul hX hδ (Q.w_near v.1 b)
  exact ((h1.mono hX hδ (by norm_num)).sub hX hδ h2).mono hX hδ (by norm_num)

/-- Inverse square root of the Gram matrix. -/
def gramS (T : TileConfig P H s l) : Matrix (PortIdx T) (PortIdx T) ℂ :=
  rieszInvSqrt (localPortEnergyGram T.Q_0 (H.clock 0) T.t)
    (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1

lemma localL_eq (st st' : TileExecState P H T) (V : Finset (PortIdx T)) : localLIncrement T st st' V =
    gramS T * (Matrix.of fun a b => ((lapRaw T st st' V a b : ℝ) : ℂ)) * gramS T := rfl

/-- **`recL` increment.** -/
theorem L_near (Q : Pre T X δ B R e0 h0 e h) (Q' : Pre T X δ B R e0 h0 e' h') (V : Finset (PortIdx T))
    (hS : Traces.OpNormLe (gramS T) (X ^ 100))
    (hV : IsUnit (dVV T e V).det ∧ ∀ i j, |(dVV T e V)⁻¹ i j| ≤ X ^ 20) :
    ‖localLIncrement T e e' V - localLIncrement T h h' V‖ ≤ X ^ 3742 * δ := by
  have hX := Q.hX
  have hδ := Q.hδ
  have hop : Traces.OpNormLe ((Matrix.of fun a b => ((lapRaw T e e' V a b : ℝ) : ℂ)) -
      Matrix.of fun a b => ((lapRaw T h h' V a b : ℝ) : ℂ)) (X ^ 42 * (X ^ 3500 * δ)) :=
    opNormLe_of_entryN (mul_nonneg (by linarith [one_le_pow_X hX 3500]) hδ)
      (by rw [← Finset.card_univ]; exact Q.cardP) fun a b => (lapRaw_near Q Q' V hV a b).ofReal.2.2
  have h1 := Traces.opNormLe_mul (Traces.opNormLe_mul hS hop) hS
  rw [localL_eq, localL_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
  refine ((opNormLe_iff_l2_opNorm_le _ h1.1).1 h1).trans (le_of_eq ?_)
  rw [show X ^ 3742 = X ^ 100 * (X ^ 42 * X ^ 3500) * X ^ 100 by rw [← pow_add, ← pow_add, ← pow_add]]; ring

end

end Anderson3D.GapTrans
