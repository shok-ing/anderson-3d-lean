import Anderson3D.PrefixGreenShape
import Anderson3D.PrefixGreenTree
import Anderson3D.PrefixTreeAnalysis
import Anderson3D.GapTransLap
import Anderson3D.GapTransTile

/-!
# The three port tests for a fixed shape

The stored trial tests three port records by their norms: `recJ`, `recL` and `recLN`.

* `InChart T st B c J R`: `Q_0` is the image of the integer set `B` under `v ↦ c + v`, and in the chart
  `ShapePort B` (position and kind) the records `recJ` and `rawL` are `J` and `R`.
* `cfg_inChart`: this holds for every tile of the schedule with `B = cube (sides) ρ`, once `L` is large;
  `cfg_inChart_regular`: with the sides `b, b, b` for a tile which is not the last one on an axis.
* `norm_recL_shape`: `‖recL‖ = eneNorm B β R`, `β = (t₀ t)⁻¹`: no dependence on `L` and none on the numbering.
* `tests_tendsto`: if `J`, `R` and the clocks converge and `L → ∞`, the three norms converge, to `‖J₀‖`,
  `eneNorm B β₀ R₀` and `greenNorm B b₀ R₀` (with the Green function of `ℤ³`).
* `tameOn_tests`: the same for `PrefixTree.TameOn`.
* `locRun_inChart`: for the stored trial, `J` and `R` are the explicit sums `shapeJ`, `shapeR`;
  `shapeR_symm`: the two conditions on `R` in `tameOn_tests` hold.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixGreen

open Filter Topology Set Matrix
open Anderson3D.GapAL Anderson3D.OrdinaryTile Anderson3D.StageState Anderson3D.GapA.Sched
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {B : Finset Site3D}

/-! ## The energy matrix of a shape -/

/-- Neighbours in `ℤ³`. -/
def adjZ (v v' : Site3D) : Prop := ∑ a : Fin 3, (v a - v' a).natAbs = 1

instance (v v' : Site3D) : Decidable (adjZ v v') := by unfold adjZ; infer_instance

/-- `1 + β Δ` on the set `B` (free boundary). -/
def siteZ (B : Finset Site3D) (β : ℝ) : Matrix {v // v ∈ B} {v // v ∈ B} ℂ :=
  1 + lapM fun v v' : {v // v ∈ B} => if adjZ v.1 v'.1 then β else 0

/-- Incidence of ports and positions. -/
def incZ (B : Finset Site3D) : Matrix (ShapePort B) {v // v ∈ B} ℂ :=
  Matrix.of fun a v => if a.1 = v then 1 else 0

/-- `1 + (1 + β Δ)⁻¹` on the ports. -/
def eneMat (B : Finset Site3D) (β : ℝ) : Matrix (ShapePort B) (ShapePort B) ℂ :=
  1 + incZ B * (siteZ B β)⁻¹ * (incZ B)ᴴ

/-- Norm of `recL` as a function of the raw record. -/
def eneNorm (B : Finset Site3D) (β : ℝ) (R : Matrix (ShapePort B) (ShapePort B) ℂ) : ℝ :=
  ‖CFC.sqrt (eneMat B β) * R * CFC.sqrt (eneMat B β)‖

lemma adjZ_comm (v v' : Site3D) : adjZ v v' ↔ adjZ v' v := by
  unfold adjZ
  have h : ∀ a, (v a - v' a).natAbs = (v' a - v a).natAbs := fun a => by omega
  simp only [h]

lemma siteZ_posDef {β : ℝ} (hβ : 0 ≤ β) : (siteZ B β).PosDef := by
  let f := Fintype.equivFin {v // v ∈ B}
  let w : Fin (Fintype.card {v // v ∈ B}) → Fin (Fintype.card {v // v ∈ B}) → ℝ := fun i j =>
    if adjZ (f.symm i).1 (f.symm j).1 then β else 0
  have h1 := shifted_graphLaplacian_posDef w (fun i j => if_congr (adjZ_comm _ _) rfl rfl)
    (fun i j => by change 0 ≤ ite _ _ _; split_ifs <;> simp [hβ]) zero_lt_one
  have h2 : siteZ B β = (((1 : ℝ) : ℂ) • (1 : Matrix (Fin _) (Fin _) ℂ) +
      Matrix.of fun i j => ((TrialUpdates.graphLaplacian w i j : ℝ) : ℂ)).submatrix f f := by
    have h3 := graphLaplacian_chart f w
    ext v v'
    have h4 := congrFun (congrFun h3 v) v'
    rw [Matrix.submatrix_apply] at h4
    simp only [siteZ, lapM, Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.of_apply, f.injective.eq_iff, h4, Complex.ofReal_one, one_smul]
    simp only [w, Equiv.symm_apply_apply]
  rw [h2]
  exact h1.submatrix f.injective

lemma incZ_sq : (incZ B)ᴴ * incZ B = (2 : ℂ) • (1 : Matrix {v // v ∈ B} {v // v ∈ B} ℂ) := by
  ext v v'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [incZ, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_bool, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single v]
  · by_cases h : v = v'
    · simp [h]; norm_num
    · simp [h]
  · intro u _ hu; simp [hu]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma eneMat_posSemidef {β : ℝ} (hβ : 0 ≤ β) : (eneMat B β).PosSemidef :=
  Matrix.PosSemidef.one.add ((siteZ_posDef hβ).inv.posSemidef.mul_mul_conjTranspose_same (incZ B))

/-- Woodbury identity for the energy matrix. -/
lemma eneMat_inv {β : ℝ} (hβ : 0 ≤ β) :
    (1 - incZ B * ((2 : ℂ) • 1 + siteZ B β)⁻¹ * (incZ B)ᴴ) * eneMat B β = 1 := by
  set A := siteZ B β with hA
  set E : Matrix {v // v ∈ B} {v // v ∈ B} ℂ := (2 : ℂ) • 1 + A with hE
  set Q := incZ B
  have hAp : A.PosDef := siteZ_posDef hβ
  have hEp : E.PosDef := by
    have h1 : ((2 : ℂ) • (1 : Matrix {v // v ∈ B} {v // v ∈ B} ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by norm_num)
    exact Matrix.PosDef.posSemidef_add h1 hAp
  have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hAp.isUnit)
  have h2 : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hEp.isUnit)
  have h3 : Qᴴ * Q = E - A := by rw [incZ_sq, hE, add_sub_cancel_right]
  have h4 : E⁻¹ * (Qᴴ * Q) * A⁻¹ = A⁻¹ - E⁻¹ := by
    rw [h3, Matrix.mul_sub, Matrix.sub_mul, h2, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
  have h5 : Q * E⁻¹ * Qᴴ * (Q * A⁻¹ * Qᴴ) = Q * A⁻¹ * Qᴴ - Q * E⁻¹ * Qᴴ := by
    calc Q * E⁻¹ * Qᴴ * (Q * A⁻¹ * Qᴴ) = Q * (E⁻¹ * (Qᴴ * Q) * A⁻¹) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h4, Matrix.mul_sub, Matrix.sub_mul]
  unfold eneMat
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, h5]
  abel

/-! ## Charts by position and kind -/

section Tile

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- The set `Q_0` is the image of `B`, and in the chart by position and kind the records are `J`, `R`. -/
structure InChart (T : TileConfig P H s l) (st : TileExecState P H T) (B : Finset Site3D) (c : Torus3D H.L)
    (J R : Matrix (ShapePort B) (ShapePort B) ℂ) : Prop where
  set_eq : T.Q_0 = B.image fun v => c + red H.L v
  inj : Set.InjOn (fun v => c + red H.L v) (B : Set Site3D)
  near : ∀ v ∈ B, ∀ v' ∈ B, ∀ a, 2 * (v a - v' a).natAbs ≤ H.L
  chart : ∃ e : ShapePort B ≃ PortIdx T, (∀ a, portSite T (e a) = c + red H.L a.1.1) ∧
    (∀ a, portIsBit T (e a) = a.2) ∧ st.recJ.submatrix e e = J ∧ (rawL T st).submatrix e e = R

/-- The chart is unique, so `J` and `R` are functions of the state. -/
theorem chart_unique {T : TileConfig P H s l} {c : Torus3D H.L} {e e' : ShapePort B ≃ PortIdx T}
    (h : ∀ a, portSite T (e a) = c + red H.L a.1.1) (h' : ∀ a, portSite T (e' a) = c + red H.L a.1.1)
    (hb : ∀ a, portIsBit T (e a) = a.2) (hb' : ∀ a, portIsBit T (e' a) = a.2) : e = e' :=
  Equiv.ext fun a => portIdx_eq_of_site_bit T ((h a).trans (h' a).symm) ((hb a).trans (hb' a).symm)

variable {T : TileConfig P H s l} {st : TileExecState P H T} {c : Torus3D H.L}
  {J R : Matrix (ShapePort B) (ShapePort B) ℂ}

lemma torusAdj_iff (hn : ∀ v ∈ B, ∀ v' ∈ B, ∀ a, 2 * (v a - v' a).natAbs ≤ H.L) (v v' : {v // v ∈ B}) :
    ResetGeom.torusAdj H.L (c + red H.L v.1) (c + red H.L v'.1) ↔ adjZ v.1 v'.1 := by
  unfold ResetGeom.torusAdj ResetGeom.torusL1Dist adjZ
  have h : ∀ a, ResetGeom.zmodDist ((c + red H.L v.1) a) ((c + red H.L v'.1) a) = (v.1 a - v'.1 a).natAbs :=
    fun a => zmodDist_eq (c a) (v.1 a) (v'.1 a) (hn v.1 v.2 v'.1 v'.2 a)
  simp only [h]

/-- **The energy matrix of the ports depends on the shape and on `t₀ t` only.** -/
theorem portGram_inv (h : InChart T st B c J R) {t0 t : ℝ} (ht : 0 < t0 * t) :
    (portGram T.Q_0 t0 t fun a : ShapePort B => c + red H.L a.1.1)⁻¹ = eneMat B (t0 * t)⁻¹ := by
  let f : {v // v ∈ B} → {x // x ∈ T.Q_0} := fun v =>
    ⟨c + red H.L v.1, by rw [h.set_eq]; exact Finset.mem_image_of_mem _ v.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun v v' hv => Subtype.ext (h.inj v.2 v'.2 (congrArg Subtype.val hv)), fun x => ?_⟩
    obtain ⟨v, hv, h1⟩ := Finset.mem_image.1 ((Finset.ext_iff.1 h.set_eq x.1).1 x.2)
    exact ⟨⟨v, hv⟩, Subtype.ext h1⟩
  let q := Equiv.ofBijective f hf
  have hq : ∀ v, (q v).1 = c + red H.L v.1 := fun v => rfl
  have hA : (siteGram T.Q_0 t0 t).submatrix q q = (2 : ℂ) • 1 + siteZ B (t0 * t)⁻¹ := by
    have h1 := graphLaplacian_chart q
      (fun x y : {x // x ∈ T.Q_0} => if ResetGeom.torusAdj H.L x.1 y.1 then (t0 * t)⁻¹ else 0)
    simp only [hq, torusAdj_iff h.near] at h1
    ext v v'
    have h2 := congrFun (congrFun h1 v) v'
    rw [Matrix.submatrix_apply] at h2
    simp only [siteGram, siteZ, lapM, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, q.injective.eq_iff, h2]
  have hP : ∀ (a : ShapePort B) (v : {v // v ∈ B}),
      portInc T.Q_0 (fun a : ShapePort B => c + red H.L a.1.1) a (q v) = incZ B a v := fun a v => by
    unfold portInc incZ
    rw [Matrix.of_apply, Matrix.of_apply]
    refine if_congr ⟨fun h1 => Subtype.ext (h.inj a.1.2 v.2 h1), fun h1 => by subst h1; rfl⟩ rfl rfl
  have h1 : portGram T.Q_0 t0 t (fun a : ShapePort B => c + red H.L a.1.1) =
      1 - incZ B * ((2 : ℂ) • 1 + siteZ B (t0 * t)⁻¹)⁻¹ * (incZ B)ᴴ := by
    unfold portGram
    rw [← hA, Matrix.inv_submatrix_equiv]
    congr 1
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, ← hP]
    rw [Equiv.sum_comp q fun y => (∑ x, portInc T.Q_0 (fun a : ShapePort B => c + red H.L a.1.1) a (q x) *
      (siteGram T.Q_0 t0 t)⁻¹ (q x) y) * star (portInc T.Q_0 (fun a : ShapePort B => c + red H.L a.1.1) b y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Equiv.sum_comp q fun x => portInc T.Q_0 (fun a : ShapePort B => c + red H.L a.1.1) a x *
      (siteGram T.Q_0 t0 t)⁻¹ x y]
  rw [h1]
  exact Matrix.inv_eq_right_inv (eneMat_inv (inv_nonneg.2 ht.le))

theorem norm_recJ_shape (h : InChart T st B c J R) : ‖st.recJ‖ = ‖J‖ := by
  obtain ⟨e, -, -, h1, -⟩ := h.chart
  rw [norm_recJ_chart st e, h1]

/-- **The norm of `recL`**: neither `L` nor a numbering occurs on the right side. -/
theorem norm_recL_shape (h : InChart T st B c J R) : ‖st.recL‖ = eneNorm B (H.clock 0 * T.t)⁻¹ R := by
  obtain ⟨e, h1, -, -, h2⟩ := h.chart
  rw [norm_recL_chart st e h1, h2, portGram_inv h (tb_pos T)]
  rfl

end Tile

/-! ## The limit of `recLN` -/

/-- `1 + b G(p a - p a')` on the ports of a shape. -/
def greenS (B : Finset Site3D) (b : ℝ) : Matrix (ShapePort B) (ShapePort B) ℂ :=
  1 + Matrix.of fun a a' => ((b * latGreen (a.1.1 - a'.1.1) : ℝ) : ℂ)

/-- Limit of the norm of `recLN`. -/
def greenNorm (B : Finset Site3D) (b : ℝ) (R : Matrix (ShapePort B) (ShapePort B) ℂ) : ℝ :=
  ‖CFC.sqrt (greenS B b) * R * CFC.sqrt (greenS B b)‖

/-- An enumeration of the ports of a shape, used in proofs only. -/
def enumS (B : Finset Site3D) : Fin (Fintype.card (ShapePort B)) ≃ ShapePort B :=
  (Fintype.equivFin _).symm

lemma greenNorm_eq {b : ℝ} (hb : 0 ≤ b) (R : Matrix (ShapePort B) (ShapePort B) ℂ) :
    greenNorm B b R = limNorm (fun i => (enumS B i).1.1) b (R.submatrix (enumS B) (enumS B)) := by
  have h1 : (greenS B b).submatrix (enumS B) (enumS B) = capMat (fun i => (enumS B i).1.1) 0 b := by
    ext i j
    simp only [greenS, capMat, Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
      (enumS B).injective.eq_iff, zero_add]
  have h2 : (greenS B b).PosSemidef := by
    have h3 := (capMat_posSemidef (fun i => (enumS B i).1.1) le_rfl hb).submatrix (enumS B).symm
    rw [← h1, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h3
    exact h3
  have h4 : (CFC.sqrt (greenS B b)).submatrix (enumS B) (enumS B) =
      capRoot (fun i => (enumS B i).1.1) 0 b := by
    refine (CFC.sqrt_unique ?_ ((CFC.sqrt_nonneg _).posSemidef.submatrix (enumS B)).nonneg).symm
    rw [Matrix.submatrix_mul_equiv, CFC.sqrt_mul_sqrt_self _ h2.nonneg, h1]
  unfold greenNorm limNorm
  rw [← norm_chart (enumS B), sandwich_chart, h4]

/-! ## Convergence -/

section Conv

variable {X : Type*} {P : X → ScaleParams} {H : ∀ x, HorizonConfig (P x)} {s j : X → ℕ}
  {T : ∀ x, TileConfig (P x) (H x) (s x) (j x)} {c : ∀ x, Torus3D (H x).L} {b₀ : ℝ}

lemma eneNorm_tendsto {l : Filter X} {β : X → ℝ} {β₀ : ℝ} (hβ : ∀ x, 0 ≤ β x) (hβ₀ : 0 ≤ β₀)
    (ht : Tendsto β l (𝓝 β₀)) {R : X → Matrix (ShapePort B) (ShapePort B) ℂ}
    {R₀ : Matrix (ShapePort B) (ShapePort B) ℂ} (hR : Tendsto R l (𝓝 R₀)) :
    Tendsto (fun x => eneNorm B (β x) (R x)) l (𝓝 (eneNorm B β₀ R₀)) := by
  have hw : ∀ v v' : {v // v ∈ B}, Continuous fun β : ℝ => if adjZ v.1 v'.1 then β else 0 := fun v v' => by
    split_ifs
    · exact continuous_id
    · exact continuous_const
  have h1 : Continuous fun β : ℝ => siteZ B β := by
    refine continuous_const.add (continuous_matrix fun v v' => Complex.continuous_ofReal.comp ?_)
    unfold TrialUpdates.graphLaplacian
    split_ifs
    · refine continuous_finsetSum _ fun u _ => ?_
      split_ifs
      · exact continuous_const
      · exact hw v u
    · exact (hw v v').neg
  have h2 : Tendsto (fun x => (siteZ B (β x))⁻¹) l (𝓝 (siteZ B β₀)⁻¹) :=
    (PrefixTree.continuousAt_matrix_inv ((Matrix.isUnit_iff_isUnit_det _).1
      (siteZ_posDef hβ₀).isUnit)).tendsto.comp ((h1.tendsto β₀).comp ht)
  have h3 : Tendsto (fun x => eneMat B (β x)) l (𝓝 (eneMat B β₀)) :=
    (((((continuous_const (y := incZ B)).matrix_mul continuous_id).matrix_mul
      (continuous_const (y := (incZ B)ᴴ))).tendsto _).comp h2).const_add 1
  have h4 : Tendsto (fun x => CFC.sqrt (eneMat B (β x))) l (𝓝 (CFC.sqrt (eneMat B β₀))) :=
    tendsto_root (CFC.sqrt_nonneg _).posSemidef
      (by rw [CFC.sqrt_mul_sqrt_self _ (eneMat_posSemidef hβ₀).nonneg]; exact h3)
      (Eventually.of_forall fun x => ⟨(CFC.sqrt_nonneg _).posSemidef,
        CFC.sqrt_mul_sqrt_self _ (eneMat_posSemidef (hβ x)).nonneg⟩)
  exact ((h4.mul hR).mul h4).norm

/-- **The three tests converge**, for a fixed shape `B`, along any horizons with `L → ∞`. -/
theorem tests_tendsto {l : Filter X} (hL : Tendsto (fun x => (H x).L) l atTop) (hb₀ : 0 < b₀)
    (hb : Tendsto (fun x => (H x).clock 0 * (T x).t) l (𝓝 b₀))
    {st : ∀ x, TileExecState (P x) (H x) (T x)} {J R : X → Matrix (ShapePort B) (ShapePort B) ℂ}
    {J₀ R₀ : Matrix (ShapePort B) (ShapePort B) ℂ}
    (hch : ∀ᶠ x in l, InChart (T x) (st x) B (c x) (J x) (R x))
    (hJ : Tendsto J l (𝓝 J₀)) (hR : Tendsto R l (𝓝 R₀)) (hH : R₀ᴴ = R₀) (h1 : R₀ *ᵥ (fun _ => 1) = 0) :
    Tendsto (fun x => ‖(st x).recJ‖) l (𝓝 ‖J₀‖) ∧
      Tendsto (fun x => ‖(st x).recL‖) l (𝓝 (eneNorm B b₀⁻¹ R₀)) ∧
      Tendsto (fun x => ‖recLN (T x) (st x)‖) l (𝓝 (greenNorm B b₀ R₀)) := by
  refine ⟨hJ.norm.congr' (hch.mono fun x h => (norm_recJ_shape h).symm), ?_, ?_⟩
  · exact (eneNorm_tendsto (fun x => inv_nonneg.2 (tb_pos (T x)).le) (inv_nonneg.2 hb₀.le) (hb.inv₀ hb₀.ne')
      hR).congr' (hch.mono fun x h => (norm_recL_shape h).symm)
  · let g := enumS B
    have h2 := testNorm_tendsto (l := l) (L := fun x => (H x).L) (p := fun i => (g i).1.1)
      (π := fun x i => c x + red (H x).L (g i).1.1) (b := fun x => (H x).clock 0 * (T x).t) hL
      (fun x => tb_pos (T x)) hb hb₀.le
      (Eventually.of_forall fun x a a' => by funext i; simp [red])
      (R := fun x => (R x).submatrix g g) (R₀ := R₀.submatrix g g)
      (((Continuous.matrix_submatrix continuous_id g g).tendsto R₀).comp hR)
      (by rw [Matrix.conjTranspose_submatrix, hH]) (by
        funext a
        have h := congrFun h1 (g a)
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, mul_one, Pi.zero_apply] at h ⊢
        rw [← h]
        exact Equiv.sum_comp g fun c => R₀ (g a) c)
    rw [← greenNorm_eq hb₀.le] at h2
    refine h2.congr' (hch.mono fun x h => ?_)
    obtain ⟨e, h3, -, -, h4⟩ := h.chart
    change _ = ‖recLN (T x) (st x)‖
    rw [norm_recLN_reindex (T x) (st x) (g.trans e)]
    have h5 : portSite (T x) ∘ (g.trans e) = fun i => c x + red (H x).L (g i).1.1 := funext fun i => h3 (g i)
    have h6 : (rawL (T x) (st x)).submatrix (g.trans e) (g.trans e) = (R x).submatrix g g := by rw [← h4]; rfl
    rw [h5, h6]

/-- **Rule for the run**: if the records are tame in the chart of a fixed shape, so are the three tests. -/
theorem tameOn_tests {l : ℝ → Filter X} {C : Set ℝ} (hL : ∀ κ ∈ C, Tendsto (fun x => (H x).L) (l κ) atTop)
    (hb₀ : 0 < b₀) (hb : ∀ κ ∈ C, Tendsto (fun x => (H x).clock 0 * (T x).t) (l κ) (𝓝 b₀))
    {st : ℝ → ∀ x, TileExecState (P x) (H x) (T x)} {J R : ℝ → X → Matrix (ShapePort B) (ShapePort B) ℂ}
    (hch : ∀ κ ∈ C, ∀ᶠ x in l κ, InChart (T x) (st κ x) B (c x) (J κ x) (R κ x))
    (hJ : PrefixTree.TameOn l C J) (hR : PrefixTree.TameOn l C R)
    (hN : ∀ κ ∈ C, ∀ᶠ x in l κ, (R κ x)ᴴ = R κ x ∧ R κ x *ᵥ (fun _ => 1) = 0) :
    PrefixTree.TameOn l C (fun κ x => ‖(st κ x).recJ‖) ∧ PrefixTree.TameOn l C (fun κ x => ‖(st κ x).recL‖) ∧
      PrefixTree.TameOn l C fun κ x => ‖recLN (T x) (st κ x)‖ := by
  obtain ⟨E, Y, hE, hY, h⟩ := hJ.prodMk hR
  have key : ∀ κ ∈ C, κ ∉ E → ∃ y ∈ Y, Tendsto (fun x => ‖(st κ x).recJ‖) (l κ) (𝓝 ‖y.1‖) ∧
      Tendsto (fun x => ‖(st κ x).recL‖) (l κ) (𝓝 (eneNorm B b₀⁻¹ y.2)) ∧
      Tendsto (fun x => ‖recLN (T x) (st κ x)‖) (l κ) (𝓝 (greenNorm B b₀ y.2)) := fun κ hκ hn => by
    obtain ⟨y, hy, ht⟩ := h κ hκ hn
    refine ⟨y, hy, ?_⟩
    rcases eq_or_neBot (l κ) with h0 | h0
    · rw [h0]; exact ⟨tendsto_bot, tendsto_bot, tendsto_bot⟩
    have htJ : Tendsto (J κ) (l κ) (𝓝 y.1) := (continuous_fst.tendsto y).comp ht
    have htR : Tendsto (R κ) (l κ) (𝓝 y.2) := (continuous_snd.tendsto y).comp ht
    refine tests_tendsto (hL κ hκ) hb₀ (hb κ hκ) (hch κ hκ) htJ htR ?_ ?_
    · exact tendsto_nhds_unique_of_eventuallyEq
        (((Continuous.matrix_conjTranspose continuous_id).tendsto y.2).comp htR) htR
        ((hN κ hκ).mono fun x h => h.1)
    · exact tendsto_nhds_unique_of_eventuallyEq
        (((Continuous.matrix_mulVec continuous_id continuous_const).tendsto y.2).comp htR)
        (tendsto_const_nhds (x := (0 : ShapePort B → ℂ))) ((hN κ hκ).mono fun x h => h.2)
  refine ⟨⟨E, (fun y => ‖y.1‖) '' Y, hE, hY.image _, fun κ hκ hn => ?_⟩,
    ⟨E, (fun y => eneNorm B b₀⁻¹ y.2) '' Y, hE, hY.image _, fun κ hκ hn => ?_⟩,
    ⟨E, (fun y => greenNorm B b₀ y.2) '' Y, hE, hY.image _, fun κ hκ hn => ?_⟩⟩
  · obtain ⟨y, hy, h1, -, -⟩ := key κ hκ hn; exact ⟨_, mem_image_of_mem _ hy, h1⟩
  · obtain ⟨y, hy, -, h1, -⟩ := key κ hκ hn; exact ⟨_, mem_image_of_mem _ hy, h1⟩
  · obtain ⟨y, hy, -, -, h1⟩ := key κ hκ hn; exact ⟨_, mem_image_of_mem _ hy, h1⟩

end Conv

/-! ## The stored trial -/

section Run

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

lemma symS_adv (A_pass : ℝ) {st pre : TileExecState P H T} (h : GapTrans.SymS T st) (V : Finset (PortIdx T))
    (f : Torus3D H.L → Torus3D H.L → Bool) (hG : ∃ Z d, pre.fullG = woodburyUpdateRes st.fullG Z d) :
    GapTrans.SymS T (clearStop (advanceTileRecords T A_pass st pre V f)) := by
  obtain ⟨Z, d, h1⟩ := hG
  exact h.edit rfl h1

/-- One step keeps the inverse symmetric and `recL` in the class of the symmetric Laplacians. -/
theorem symS_step (A_pass : ℝ) (ω : TileOmega P H T) {st : TileExecState P H T} (h : GapTrans.SymS T st) :
    GapTrans.SymS T (clearStop (stepTileExec T A_pass ω st)) := by
  unfold stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  swap
  · rw [dite_eq_right hk]; exact ⟨h.G, h.L⟩
  rw [dite_eq_left hk]
  by_cases h1 : st.stopped = true
  · rw [ite_eq_left h1]; exact ⟨h.G, h.L⟩
  rw [ite_eq_right h1]
  dsimp only
  by_cases h2 : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
  swap
  · rw [dite_eq_right h2]; exact ⟨h.G, h.L⟩
  rw [dite_eq_left h2]
  set x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'h2
  by_cases h3 : (st.curSt.site x).kind = .terminal
  · rw [ite_eq_left h3]; exact ⟨h.G, h.L⟩
  rw [ite_eq_right h3]
  by_cases h4 : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
  · rw [ite_eq_left h4]; refine symS_adv A_pass h _ _ ?_; dsimp only; exact ⟨_, _, rfl⟩
  rw [ite_eq_right h4]
  by_cases h5 : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
  · rw [ite_eq_left h5]
    by_cases h6 : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) x).aborted = true
    · rw [ite_eq_left h6]; exact ⟨h.G, h.L⟩
    · rw [ite_eq_right h6]; refine symS_adv A_pass h _ _ ?_; dsimp only; exact ⟨_, _, rfl⟩
  · rw [ite_eq_right h5]; refine symS_adv A_pass h _ _ ?_; dsimp only; exact ⟨_, _, rfl⟩

variable (T) (B₀ : Finset (Torus3D H.L)) (E : ℝ) (rec : Torus3D H.L → SiteData) (mass : Torus3D H.L → ℝ)
  (sgn : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T)

theorem symS_locRun (hL : 3 ≤ H.L) (n : ℕ) : GapTrans.SymS T (GapLoc.locRun T B₀ E rec mass sgn A_pass n ω) := by
  induction n with
  | zero => exact ⟨GapTrans.boxRes_symm hL _ _ _ _, GapTrans.LapS.zero⟩
  | succ n ih => exact symS_step A_pass ω ih

theorem rawLap_locRun (hL : 3 ≤ H.L) (n : ℕ) : RawLap T (GapLoc.locRun T B₀ E rec mass sgn A_pass n ω) := by
  refine rawLap_run_of_recL T A_pass (fun n => GapLoc.locRun T B₀ E rec mass sgn A_pass n ω) rfl
    (fun j => ⟨ω, rfl⟩) n ?_
  obtain ⟨w, hw, h⟩ := (symS_locRun T B₀ E rec mass sgn A_pass ω hL n).L
  rw [h]
  exact rieszLMat_isHermitian T w hw

/-- `recJ` after `n` steps in the chart of the shape `B` with base point `c`. -/
def shapeJ (B : Finset Site3D) (c : Torus3D H.L) (n : ℕ) : Matrix (ShapePort B) (ShapePort B) ℂ :=
  ∑ i ∈ Finset.range n, chartJ (fun a : ShapePort B => c + red H.L a.1.1) (fun a => a.2)
    (siteRun T B₀ E rec mass sgn A_pass ω i) (siteRun T B₀ E rec mass sgn A_pass ω (i + 1))
    (stepDel T ω (siteRun T B₀ E rec mass sgn A_pass ω i))

/-- `rawL` after `n` steps in the chart of the shape `B` with base point `c`. -/
def shapeR (B : Finset Site3D) (c : Torus3D H.L) (n : ℕ) : Matrix (ShapePort B) (ShapePort B) ℂ :=
  ∑ i ∈ Finset.range n, chartR (fun a : ShapePort B => c + red H.L a.1.1) (fun a => a.2)
    (siteRun T B₀ E rec mass sgn A_pass ω i) (siteRun T B₀ E rec mass sgn A_pass ω (i + 1))
    (stepDel T ω (siteRun T B₀ E rec mass sgn A_pass ω i))

variable {T} {B : Finset Site3D} {c : Torus3D H.L}

/-- **The stored trial in the chart of its shape.** -/
theorem locRun_inChart (hQ : T.Q_0 = B.image fun v => c + red H.L v)
    (hinj : Set.InjOn (fun v => c + red H.L v) (B : Set Site3D))
    (hn : ∀ v ∈ B, ∀ v' ∈ B, ∀ a, 2 * (v a - v' a).natAbs ≤ H.L) (n : ℕ) :
    InChart T (GapLoc.locRun T B₀ E rec mass sgn A_pass n ω) B c
      (shapeJ T B₀ E rec mass sgn A_pass ω B c n) (shapeR T B₀ E rec mass sgn A_pass ω B c n) := by
  obtain ⟨e, h1, h2⟩ := exists_chart T hQ hinj
  obtain ⟨-, h3, h4⟩ := locRun_chart e h1 h2 B₀ E rec mass sgn A_pass ω n
  exact ⟨hQ, hinj, hn, e, h1, h2, h3, h4⟩

/-- The conditions on `R` in `tameOn_tests`. -/
theorem InChart.symm {st : TileExecState P H T} {J R : Matrix (ShapePort B) (ShapePort B) ℂ}
    (h : InChart T st B c J R) (hr : RawLap T st) : Rᴴ = R ∧ R *ᵥ (fun _ => 1) = 0 := by
  obtain ⟨e, -, -, -, h1⟩ := h.chart
  subst h1
  refine ⟨by rw [Matrix.conjTranspose_submatrix, hr.1], ?_⟩
  funext a
  have h2 := congrFun hr.2 (e a)
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, mul_one, Pi.zero_apply] at h2 ⊢
  rw [← h2]
  exact Equiv.sum_comp e fun b => rawL T st (e a) b

theorem shapeR_symm (hL : 3 ≤ H.L) (hQ : T.Q_0 = B.image fun v => c + red H.L v)
    (hinj : Set.InjOn (fun v => c + red H.L v) (B : Set Site3D))
    (hn : ∀ v ∈ B, ∀ v' ∈ B, ∀ a, 2 * (v a - v' a).natAbs ≤ H.L) (n : ℕ) :
    (shapeR T B₀ E rec mass sgn A_pass ω B c n)ᴴ = shapeR T B₀ E rec mass sgn A_pass ω B c n ∧
      shapeR T B₀ E rec mass sgn A_pass ω B c n *ᵥ (fun _ => 1) = 0 :=
  (locRun_inChart B₀ E rec mass sgn A_pass ω hQ hinj hn n).symm (rawLap_locRun T B₀ E rec mass sgn A_pass ω hL n)

end Run

/-! ## The tiles of the schedule -/

section Sched

variable {P : ScaleParams} {H : HorizonConfig P}

/-- The geometric hypotheses of `locRun_inChart` for every tile of the schedule. -/
theorem cfg_geom (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool)
    (hL : 2 * (2 * side H s + 2 * radQ H s I.B) ≤ H.L) :
    let B := cube (tw (I.grid s) k) (radQ H s I.B)
    let c := corner (I.grid s) k
    (I.cfg s k aux).Q_0 = B.image (fun v => c + red H.L v) ∧
      Set.InjOn (fun v => c + red H.L v) (B : Set Site3D) ∧
      ∀ v ∈ B, ∀ v' ∈ B, ∀ a, 2 * (v a - v' a).natAbs ≤ H.L := by
  have hw : ∀ a, tw (I.grid s) k a < 2 * side H s := fun a => (tw_bounds (I.grid s) k a).2
  refine ⟨enl_tile_eq (I.grid s) k (radQ H s I.B), cube_injOn _ fun a => ?_, fun v hv v' hv' a => ?_⟩
  · have := hw a; omega
  · have h3 := mem_cube.1 hv a
    have h4 := mem_cube.1 hv' a
    have := hw a
    omega

/-- **Every tile of the schedule has the shape `cube (sides) ρ`**, seam included. -/
theorem cfg_inChart (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool)
    (hL : 2 * (2 * side H s + 2 * radQ H s I.B) ≤ H.L) (st : TileExecState P H (I.cfg s k aux)) :
    ∃ J R, InChart (I.cfg s k aux) st (cube (tw (I.grid s) k) (radQ H s I.B)) (corner (I.grid s) k) J R := by
  obtain ⟨h1, h2, h3⟩ := cfg_geom I s k aux hL
  obtain ⟨e, h4, h5⟩ := exists_chart _ h1 h2
  exact ⟨_, _, h1, h2, h3, e, h4, h5, rfl, rfl⟩

/-- **A tile which is not the last one on any axis**: the shape depends on the rounded sizes only. -/
theorem cfg_inChart_regular (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool)
    (hk : Regular (I.grid s) k) {b ρ : ℕ} (hb : side H s = b) (hρ : radQ H s I.B = ρ)
    (hL : 2 * (2 * b + 2 * ρ) ≤ H.L) (st : TileExecState P H (I.cfg s k aux)) :
    ∃ J R, InChart (I.cfg s k aux) st (cube (fun _ => b) ρ) (corner (I.grid s) k) J R := by
  subst hb hρ
  have h := cfg_inChart I s k aux hL st
  rw [tw_regular (I.grid s) k hk] at h
  exact h

end Sched

end

end Anderson3D.PrefixGreen
