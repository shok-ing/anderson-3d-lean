import Anderson3D.PrefixGreenGram
import Anderson3D.GapLocIface

/-!
# The port records do not depend on the numbering of the ports

The ports of a tile are numbered by `Q_0.equivFin`, an arbitrary bijection.  Three records are indexed by
ports: `recJ`, `recL` and `recLN`.

A *chart* is an equivalence `e : ι ≃ PortIdx T`.  In a chart, a port `a : ι` is known by its site
`portSite T (e a)` and its kind `portIsBit T (e a)`.

* `localJIncrement_chart`, `lapInc_chart`: the increments of the records in a chart are given by formulas
  (`jInc`, `lapInc`) in the site and the kind only.
* `localPortEnergyGram_chart`: the energy matrix in a chart is `portGram`, defined from the set `Q_0`.
* `stepDel`, `step_chart`: one step of the trial in a chart, for `recJ` and for the raw Laplacian `rawL`.
* `norm_recJ_chart`, `norm_recL_chart`, `norm_recLN_chart`: the three tested norms in a chart.
* `step_forget`: in the stored trial the other fields do not depend on `recJ`, `recL`.
* `siteRun`, `locRun_chart`: the stored trial after `n` steps: the other fields are those of `siteRun`, and
  `recJ`, `rawL` in a chart are explicit sums over `siteRun`.

So the tests are functions of data without numbering: the sites and kinds of the ports in any chart, and
the fields indexed by sites.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixGreen

open Filter Topology Set Matrix
open Anderson3D.GapAL Anderson3D.OrdinaryTile Anderson3D.StageState
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

/-! ## Schur complements in a chart -/

section Schur

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Correction `∑ A a u (M_VV)⁻¹ B v b` of a Schur complement. -/
def schur {R : Type*} [CommRing R] (M : Matrix ι ι R) (A B : ι → ι → R) (V : Finset ι) (a b : ι) : R :=
  ∑ u : {v // v ∈ V}, ∑ v : {v // v ∈ V},
    A a u.1 * (Matrix.of fun x y : {v // v ∈ V} => M x.1 y.1)⁻¹ u v * B v.1 b

omit [Fintype ι] [Fintype κ] in
lemma schur_chart {R : Type*} [CommRing R] (e : ι ≃ κ) (M : Matrix κ κ R) (A B : κ → κ → R) (V : Finset κ)
    (a b : ι) : schur M A B V (e a) (e b) =
      schur (M.submatrix e e) (fun x y => A (e x) (e y)) (fun x y => B (e x) (e y))
        (V.map e.symm.toEmbedding) a b := by
  let f : {v // v ∈ V.map e.symm.toEmbedding} ≃ {v // v ∈ V} :=
    e.subtypeEquiv fun x => by simp [Finset.mem_map_equiv]
  have hf : ∀ u, (f u).1 = e u.1 := fun u => rfl
  unfold schur
  rw [← Equiv.sum_comp f]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp f]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : (Matrix.of fun x y : {v // v ∈ V.map e.symm.toEmbedding} => (M.submatrix e e) x.1 y.1) =
      (Matrix.of fun x y : {v // v ∈ V} => M x.1 y.1).submatrix f f := rfl
  rw [h, Matrix.inv_submatrix_equiv, Matrix.submatrix_apply, hf, hf]

lemma graphLaplacian_chart (e : ι ≃ κ) (w : κ → κ → ℝ) :
    (TrialUpdates.graphLaplacian w).submatrix e e = TrialUpdates.graphLaplacian fun a b => w (e a) (e b) := by
  ext a b
  change (if e a = e b then ∑ u : κ, if u = e a then 0 else w (e a) u else -w (e a) (e b)) =
    if a = b then ∑ u : ι, if u = a then 0 else w (e a) (e u) else -w (e a) (e b)
  by_cases h : a = b
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun u _ => by simp only [e.injective.eq_iff]
  · rw [ite_eq_right h, ite_eq_right (e.injective.ne h)]

end Schur

/-! ## Increments from sites and kinds -/

section Tile

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mass of the port of kind `β` at the site `i`. -/
def massAt (st : TileExecState P H T) (i : Torus3D H.L) (β : Bool) : ℝ :=
  if i ∉ st.curSt.activeSet then 0
  else if i ∈ st.remSlots then
    if β then P.w else P.q
  else
    if β then 0 else st.portMass i

lemma tilePortMass2_eq (st : TileExecState P H T) (p : PortIdx T) :
    tilePortMass2 T st p = massAt st (portSite T p) (portIsBit T p) := rfl

variable (site : ι → Torus3D H.L) (bit : ι → Bool)

/-- Transfer matrix of the ports. -/
def tAt (st : TileExecState P H T) : Matrix ι ι ℂ :=
  TrialUpdates.portT site (fun a => massAt st (site a) (bit a)) (tilePhysH T st)

/-- Weight of a port. -/
def pAt (st : TileExecState P H T) (a : ι) : ℝ :=
  TrialUpdates.portP site (fun a => massAt st (site a) (bit a))
    (fun i => TrialUpdates.pSite (st.curSt.site i).rExact (tileSiteA T st i)) a

/-- Both ports survive the step. -/
def alive (st' : TileExecState P H T) (V : Finset ι) (a b : ι) : Prop :=
  0 < massAt st' (site a) (bit a) ∧ 0 < massAt st' (site b) (bit b) ∧ a ∉ V ∧ b ∉ V

open Classical in
/-- Increment of `recJ` in a chart. -/
def jInc (st st' : TileExecState P H T) (V : Finset ι) : Matrix ι ι ℂ := fun a b =>
  if alive site bit st' V a b then
    (TrialUpdates.entryK (tAt site bit st') a b - TrialUpdates.entryK (tAt site bit st) a b) -
      schur (1 - TrialUpdates.entryK (tAt site bit st)) (TrialUpdates.entryK (tAt site bit st))
        (TrialUpdates.entryK (tAt site bit st)) V a b
  else 0

/-- Edge weight of the port form. -/
def wAt (st : TileExecState P H T) (a b : ι) : ℝ :=
  pAt site bit st a * pAt site bit st b * TrialUpdates.entryF (tAt site bit st) a b

open Classical in
/-- Edge weights of the increment of the raw Laplacian in a chart. -/
def lapInc (st st' : TileExecState P H T) (V : Finset ι) (a b : ι) : ℝ :=
  if alive site bit st' V a b then
    wAt site bit st' a b - wAt site bit st a b -
      schur (TrialUpdates.graphLaplacian (wAt site bit st)) (wAt site bit st) (wAt site bit st) V a b
  else 0

/-- `2 + 1 + (t₀ t)⁻¹ Δ` on the sites of `Q`. -/
def siteGram {L : ℕ} [NeZero L] (Q : Finset (Torus3D L)) (t0 t : ℝ) :
    Matrix {x // x ∈ Q} {x // x ∈ Q} ℂ :=
  (2 : ℂ) • 1 + (1 + Matrix.of fun x y => ((TrialUpdates.graphLaplacian
    (fun x y : {x // x ∈ Q} => if ResetGeom.torusAdj L x.1 y.1 then (t0 * t)⁻¹ else 0) x y : ℝ) : ℂ))

/-- Incidence of ports and sites. -/
def portInc {L : ℕ} (Q : Finset (Torus3D L)) (site : ι → Torus3D L) : Matrix ι {x // x ∈ Q} ℂ :=
  Matrix.of fun a x => if site a = x.1 then 1 else 0

/-- Energy matrix of the ports, from the set `Q` and the sites of the ports. -/
def portGram {L : ℕ} [NeZero L] (Q : Finset (Torus3D L)) (t0 t : ℝ) (site : ι → Torus3D L) : Matrix ι ι ℂ :=
  1 - portInc Q site * (siteGram Q t0 t)⁻¹ * (portInc Q site)ᴴ

/-- Laplacian matrix with complex entries. -/
def lapM (w : ι → ι → ℝ) : Matrix ι ι ℂ := Matrix.of fun a b => ((TrialUpdates.graphLaplacian w a b : ℝ) : ℂ)

/-! ## The chart theorems -/

variable {site bit}
variable (e : ι ≃ PortIdx T) (hs : ∀ a, portSite T (e a) = site a) (hb : ∀ a, portIsBit T (e a) = bit a)

include hs hb

omit [Fintype ι] [DecidableEq ι] in
lemma mass_chart (st : TileExecState P H T) (a : ι) :
    tilePortMass2 T st (e a) = massAt st (site a) (bit a) := by rw [tilePortMass2_eq, hs, hb]

omit [Fintype ι] [DecidableEq ι] in
lemma tilePortT_chart (st : TileExecState P H T) : (tilePortT T st).submatrix e e = tAt site bit st := by
  ext a b
  simp only [Matrix.submatrix_apply, tilePortT, tAt, TrialUpdates.portT, mass_chart e hs hb, hs]

omit [Fintype ι] [DecidableEq ι] in
lemma tilePortP_chart (st : TileExecState P H T) (a : ι) : tilePortP T st (e a) = pAt site bit st a := by
  simp only [tilePortP, pAt, TrialUpdates.portP, mass_chart e hs hb, hs]

omit [Fintype ι] [DecidableEq ι] in
lemma entryK_chart (st : TileExecState P H T) (a b : ι) :
    TrialUpdates.entryK (tilePortT T st) (e a) (e b) = TrialUpdates.entryK (tAt site bit st) a b := by
  rw [← tilePortT_chart e hs hb st]; rfl

omit [Fintype ι] [DecidableEq ι] in
lemma weight_chart (st : TileExecState P H T) (a b : ι) :
    tilePortP T st (e a) * tilePortP T st (e b) * TrialUpdates.entryF (tilePortT T st) (e a) (e b) =
      wAt site bit st a b := by
  unfold wAt
  rw [tilePortP_chart e hs hb, tilePortP_chart e hs hb, ← tilePortT_chart e hs hb st]; rfl

omit [Fintype ι] [DecidableEq ι] in
lemma alive_chart (st' : TileExecState P H T) (V : Finset (PortIdx T)) (a b : ι) :
    (0 < tilePortMass2 T st' (e a) ∧ 0 < tilePortMass2 T st' (e b) ∧ e a ∉ V ∧ e b ∉ V) ↔
      alive site bit st' (V.map e.symm.toEmbedding) a b := by
  unfold alive
  rw [mass_chart e hs hb, mass_chart e hs hb, Finset.mem_map_equiv, Finset.mem_map_equiv, Equiv.symm_symm]

omit [Fintype ι] in
/-- **Increment of `recJ`.** -/
theorem localJIncrement_chart (st st' : TileExecState P H T) (V : Finset (PortIdx T)) :
    (localJIncrement T st st' V).submatrix e e = jInc site bit st st' (V.map e.symm.toEmbedding) := by
  ext a b
  let K0 := TrialUpdates.entryK (tilePortT T st)
  let K1 := TrialUpdates.entryK (tilePortT T st')
  let k0 := TrialUpdates.entryK (tAt site bit st)
  let KV : Matrix {a // a ∈ V} {a // a ∈ V} ℂ := fun u v => K0 u.1 v.1
  have hM : 1 - KV = Matrix.of fun x y : {v // v ∈ V} => (1 - K0) x.1 y.1 := by
    ext x y
    rw [Matrix.of_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.ext_iff, KV]
  have h2 : (1 - K0).submatrix e e = 1 - k0 := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, e.injective.eq_iff, K0, k0,
      entryK_chart e hs hb]
  have hS : schur (1 - K0) K0 K0 V (e a) (e b) = schur (1 - k0) k0 k0 (V.map e.symm.toEmbedding) a b := by
    have h := schur_chart e (1 - K0) K0 K0 V a b
    rw [h2] at h
    have h3 : (fun x y => K0 (e x) (e y)) = k0 := by
      funext x y; exact entryK_chart e hs hb st x y
    rw [h3] at h
    exact h
  have hK0 : K0 (e a) (e b) = k0 a b := entryK_chart e hs hb st a b
  have hK1 : K1 (e a) (e b) = TrialUpdates.entryK (tAt site bit st') a b := entryK_chart e hs hb st' a b
  have h4 := alive_chart e hs hb st' V a b
  change (if 0 < tilePortMass2 T st' (e a) ∧ 0 < tilePortMass2 T st' (e b) ∧ e a ∉ V ∧ e b ∉ V then
      (K1 (e a) (e b) - K0 (e a) (e b)) - ∑ u : {v // v ∈ V}, ∑ v : {v // v ∈ V}, K0 (e a) u.1 *
        (1 - KV)⁻¹ u v * K0 v.1 (e b)
    else 0) = _
  rw [hM]
  change (if 0 < tilePortMass2 T st' (e a) ∧ 0 < tilePortMass2 T st' (e b) ∧ e a ∉ V ∧ e b ∉ V then
      (K1 (e a) (e b) - K0 (e a) (e b)) - schur (1 - K0) K0 K0 V (e a) (e b) else 0) = _
  rw [hS, hK0, hK1]
  unfold jInc
  by_cases h : alive site bit st' (V.map e.symm.toEmbedding) a b
  · rw [ite_eq_left h, ite_eq_left (h4.2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt h4.1 h)]

/-- Edge weights of `localLIncrement` in the original numbering. -/
lemma lapInc_chart (st st' : TileExecState P H T) (V : Finset (PortIdx T)) :
    ∃ w : PortIdx T → PortIdx T → ℝ, localLIncrement T st st' V = rieszLMat T w ∧
      ∀ a b, w (e a) (e b) = lapInc site bit st st' (V.map e.symm.toEmbedding) a b := by
  let w0 : PortIdx T → PortIdx T → ℝ := fun a b =>
    tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
  let w1 : PortIdx T → PortIdx T → ℝ := fun a b =>
    tilePortP T st' a * tilePortP T st' b * TrialUpdates.entryF (tilePortT T st') a b
  refine ⟨fun a b => if 0 < tilePortMass2 T st' a ∧ 0 < tilePortMass2 T st' b ∧ a ∉ V ∧ b ∉ V then
    w1 a b - w0 a b - schur (TrialUpdates.graphLaplacian w0) w0 w0 V a b else 0, ?_, fun a b => ?_⟩
  · have h : (fun a b : PortIdx T => if 0 < tilePortMass2 T st' a ∧ 0 < tilePortMass2 T st' b ∧ a ∉ V ∧ b ∉ V then
        (if 0 < tilePortMass2 T st' a ∧ 0 < tilePortMass2 T st' b ∧ a ∉ V ∧ b ∉ V then w1 a b else 0) - w0 a b -
          schur (TrialUpdates.graphLaplacian w0) w0 w0 V a b else 0) =
        fun a b => if 0 < tilePortMass2 T st' a ∧ 0 < tilePortMass2 T st' b ∧ a ∉ V ∧ b ∉ V then
          w1 a b - w0 a b - schur (TrialUpdates.graphLaplacian w0) w0 w0 V a b else 0 := by
      funext x y
      by_cases h : 0 < tilePortMass2 T st' x ∧ 0 < tilePortMass2 T st' y ∧ x ∉ V ∧ y ∉ V
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
    rw [← h]
    rfl
  · dsimp only
    have hS := schur_chart e (TrialUpdates.graphLaplacian w0) w0 w0 V a b
    rw [graphLaplacian_chart] at hS
    have h4 := alive_chart e hs hb st' V a b
    unfold lapInc
    have h0 : (fun a b => w0 (e a) (e b)) = wAt site bit st := by
      funext a b; exact weight_chart e hs hb st a b
    have h1 : w1 (e a) (e b) = wAt site bit st' a b := weight_chart e hs hb st' a b
    have h2 : w0 (e a) (e b) = wAt site bit st a b := weight_chart e hs hb st a b
    rw [h0] at hS
    rw [hS, h1, h2]
    by_cases h : alive site bit st' (V.map e.symm.toEmbedding) a b
    · rw [ite_eq_left h, ite_eq_left (h4.2 h)]
    · rw [ite_eq_right h, ite_eq_right (mt h4.1 h)]

omit hb [Fintype ι] in
/-- **Energy matrix.**  The arbitrary numbering of `localEnergyGram` drops out. -/
theorem localPortEnergyGram_chart (t0 t : ℝ) :
    (localPortEnergyGram T.Q_0 t0 t).submatrix e e = portGram T.Q_0 t0 t site := by
  set f := T.Q_0.equivFin with hf
  have hA : (2 : ℂ) • (1 : Matrix (Fin T.Q_0.card) (Fin T.Q_0.card) ℂ) + localEnergyGram T.Q_0 t0 t =
      (siteGram T.Q_0 t0 t).submatrix f.symm f.symm := by
    have h := graphLaplacian_chart f.symm
      (fun x y : {x // x ∈ T.Q_0} => if ResetGeom.torusAdj H.L x.1 y.1 then (t0 * t)⁻¹ else 0)
    unfold siteGram localEnergyGram
    dsimp only
    rw [← hf, ← h]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      f.symm.injective.eq_iff]
  have hP : ∀ (a : ι) (j : Fin T.Q_0.card),
      portPullbackMat T.Q_0.card (e a) j = portInc T.Q_0 site a (f.symm j) := fun a j => by
    unfold portPullbackMat portInc
    rw [Matrix.of_apply, Matrix.of_apply]
    refine if_congr ?_ rfl rfl
    rw [← hs a]
    unfold portSite
    cases finSumFinEquiv.symm (e a) with
    | inl i => simp only [Sum.elim_inl, id, Subtype.val_inj, ← hf, f.symm.injective.eq_iff]
    | inr i => simp only [Sum.elim_inr, id, Subtype.val_inj, ← hf, f.symm.injective.eq_iff]
  unfold localPortEnergyGram portGram
  dsimp only
  rw [hA, Matrix.inv_submatrix_equiv]
  ext a b
  rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
  congr 1
  · simp only [e.injective.eq_iff]
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, hP]
    rw [Equiv.sum_comp f.symm fun y => (∑ x, portInc T.Q_0 site a (f.symm x) *
      (siteGram T.Q_0 t0 t)⁻¹ (f.symm x) y) * star (portInc T.Q_0 site b y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Equiv.sum_comp f.symm fun x => portInc T.Q_0 site a x * (siteGram T.Q_0 t0 t)⁻¹ x y]

end Tile

/-! ## Tested norms -/

section Norm

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The operator norm does not depend on the numbering. -/
lemma norm_chart (e : ι ≃ κ) (A : Matrix κ κ ℂ) : ‖A.submatrix e e‖ = ‖A‖ := by
  have key : ∀ {B : Matrix κ κ ℂ}, Bᴴ = B → ‖B.submatrix e e‖ = ‖B‖ := fun {B} hB => by
    have hBe : (B.submatrix e e)ᴴ = B.submatrix e e := by rw [Matrix.conjTranspose_submatrix, hB]
    have h1 := IsSelfAdjoint.spectralRadius_eq_nnnorm (a := B) hB
    have h2 := IsSelfAdjoint.spectralRadius_eq_nnnorm (a := B.submatrix e e) hBe
    have h3 : spectrum ℂ (B.submatrix e e) = spectrum ℂ B := by
      have h := AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ e.symm) B
      simpa [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply] using h
    have h4 : spectralRadius ℂ (B.submatrix e e) = spectralRadius ℂ B := spectralRadius_congr' (by
      rw [quasispectrum_eq_spectrum_union_zero, quasispectrum_eq_spectrum_union_zero, h3])
    rw [h1, h2] at h4
    exact congrArg NNReal.toReal (ENNReal.coe_injective h4)
  have h1 : ‖(Aᴴ * A).submatrix e e‖ = ‖Aᴴ * A‖ := key (by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose])
  rw [← Matrix.submatrix_mul_equiv Aᴴ A e e e, ← Matrix.conjTranspose_submatrix,
    Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose_mul_self] at h1
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 h1

lemma rieszInvSqrt_posSemidef {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) (hM : M.PosDef) :
    (rieszInvSqrt M hM).PosSemidef := by
  unfold OrdinaryTile.rieszInvSqrt
  rw [Unitary.conjStarAlgAut_apply]
  have hd : (Matrix.diagonal fun i =>
      (((√(hM.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.2 fun i => by exact_mod_cast inv_nonneg.2 (Real.sqrt_nonneg _)
  exact hd.mul_mul_conjTranspose_same _

lemma rieszInvSqrt_sq {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) (hM : M.PosDef) :
    rieszInvSqrt M hM * rieszInvSqrt M hM = M⁻¹ := by
  have h1 : rieszInvSqrt M hM * M * rieszInvSqrt M hM = 1 := rieszInvSqrt_mul_M_mul_rieszInvSqrt _ _
  have h2 : M * rieszInvSqrt M hM * rieszInvSqrt M hM = 1 := by
    rw [Matrix.mul_assoc] at h1; exact mul_eq_one_comm.1 h1
  exact (Matrix.inv_eq_right_inv (by rw [← Matrix.mul_assoc]; exact h2)).symm

/-- The inverse root in a chart. -/
lemma rieszInvSqrt_chart {D : ℕ} (e : ι ≃ Fin D) (M : Matrix (Fin D) (Fin D) ℂ) (hM : M.PosDef) :
    (rieszInvSqrt M hM).submatrix e e = CFC.sqrt (M.submatrix e e)⁻¹ := by
  refine (CFC.sqrt_unique ?_ ((rieszInvSqrt_posSemidef M hM).submatrix e).nonneg).symm
  rw [Matrix.submatrix_mul_equiv, rieszInvSqrt_sq, Matrix.inv_submatrix_equiv]

omit [DecidableEq ι] [DecidableEq κ] in
lemma sandwich_chart (e : ι ≃ κ) (S R : Matrix κ κ ℂ) :
    (S * R * S).submatrix e e = S.submatrix e e * R.submatrix e e * S.submatrix e e := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

end Norm

section Run

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {site : ι → Torus3D H.L} {bit : ι → Bool}

/-- `1 + b g_L(x - y)` on the ports. -/
def capS {L : ℕ} [NeZero L] (site : ι → Torus3D L) (b : ℝ) : Matrix ι ι ℂ :=
  1 + Matrix.of fun a c => (b : ℂ) * FreeStart.torusFreeGreen3D L (zL L) (site a - site c)

theorem norm_recJ_chart (st : TileExecState P H T) (e : ι ≃ PortIdx T) :
    ‖st.recJ‖ = ‖st.recJ.submatrix e e‖ := (norm_chart e _).symm

lemma recL_eq_rawL (st : TileExecState P H T) :
    let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
    let S := rieszInvSqrt (localPortEnergyGram T.Q_0 (H.clock 0) T.t) hM
    st.recL = S * rawL T st * S := by
  intro hM S
  have h1 : S * rieszSqrt (localPortEnergyGram T.Q_0 (H.clock 0) T.t) hM = 1 := rieszInvSqrt_mul_rieszSqrt _ _
  have h2 : rieszSqrt (localPortEnergyGram T.Q_0 (H.clock 0) T.t) hM * S = 1 := rieszSqrt_mul_rieszInvSqrt _ _
  change st.recL = S * (rieszSqrt (localPortEnergyGram T.Q_0 (H.clock 0) T.t) hM * st.recL *
    rieszSqrt (localPortEnergyGram T.Q_0 (H.clock 0) T.t) hM) * S
  calc st.recL = 1 * st.recL * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = _ := by rw [← h1]; nth_rewrite 2 [h1]; rw [← h2]; simp only [Matrix.mul_assoc]

/-- **The norm of `recL`** in a chart: the only matrix besides the raw record is `portGram`. -/
theorem norm_recL_chart (st : TileExecState P H T) (e : ι ≃ PortIdx T)
    (hs : ∀ a, portSite T (e a) = site a) :
    ‖st.recL‖ = ‖CFC.sqrt (portGram T.Q_0 (H.clock 0) T.t site)⁻¹ * (rawL T st).submatrix e e *
      CFC.sqrt (portGram T.Q_0 (H.clock 0) T.t site)⁻¹‖ := by
  rw [← norm_chart e, recL_eq_rawL st, sandwich_chart, rieszInvSqrt_chart, localPortEnergyGram_chart e hs]

/-- **The norm of `recLN`** in a chart. -/
theorem norm_recLN_chart (st : TileExecState P H T) (e : ι ≃ PortIdx T)
    (hs : ∀ a, portSite T (e a) = site a) :
    ‖recLN T st‖ = ‖CFC.sqrt (capS site (H.clock 0 * T.t)) * (rawL T st).submatrix e e *
      CFC.sqrt (capS site (H.clock 0 * T.t))‖ := by
  have h : (tInv T).submatrix e e = CFC.sqrt (capS site (H.clock 0 * T.t)) := by
    refine (CFC.sqrt_unique ?_ ((invT_posSemidef (portSite T) (tb_pos T)).submatrix e).nonneg).symm
    change (invT (portSite T) (tb_pos T)).submatrix e e * (invT (portSite T) (tb_pos T)).submatrix e e = _
    rw [Matrix.submatrix_mul_equiv, invT_sq]
    ext a c
    rw [Matrix.submatrix_apply, capL_apply]
    simp only [capS, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, e.injective.eq_iff, hs]
  rw [recLN_eq, ← norm_chart e, sandwich_chart, h]

/-- The ports deleted in one step, by site and kind; `none` if the port records do not change. -/
def stepDel (T : TileConfig P H s l) (ω : TileOmega P H T) (st : TileExecState P H T) :
    Option (Torus3D H.L → Bool → Bool) :=
  if hk : st.stepIdx < T.numSlots then
    if st.stopped then none
    else
      let c_k := omegaLehmer T ω ⟨st.stepIdx, hk⟩
      if hrem : c_k.val < st.remSlots.length then
        let x := st.remSlots[c_k.val]'hrem
        if (st.curSt.site x).kind = .terminal then none
        else if (st.curSt.site x).kind = .auxiliary ∨ T.allAux then some fun i β => decide (i = x ∧ β = true)
        else if T.isLate ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true then
          let cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
            (omegaFinalSign T st.savedSign ω) x
          if cs.aborted then none else some fun i β => decide (i ∈ cs.queried ∧ 0 < massAt st i β)
        else some fun i β => decide (i = x ∧ β = true)
      else none
  else none

/-- Ports given by site and kind. -/
def selP (T : TileConfig P H s l) (D : Torus3D H.L → Bool → Bool) : Finset (PortIdx T) :=
  Finset.univ.filter fun p => D (portSite T p) (portIsBit T p) = true

/-- Records after a step, in terms of `stepDel`. -/
def StepRec (T : TileConfig P H s l) (st st' : TileExecState P H T) :
    Option (Torus3D H.L → Bool → Bool) → Prop
  | none => st'.recJ = st.recJ ∧ st'.recL = st.recL
  | some D => st'.recJ = st.recJ + localJIncrement T st st' (selP T D) ∧
      st'.recL = st.recL + localLIncrement T st st' (selP T D)

lemma selP_slot (x : Torus3D H.L) : selP T (fun i β => decide (i = x ∧ β = true)) =
    Finset.univ.filter fun p : PortIdx T => portSite T p = x ∧ portIsBit T p = true := by
  unfold selP; simp only [decide_eq_true_eq]

lemma selP_casc (st : TileExecState P H T) (Z : Finset (Torus3D H.L)) :
    selP T (fun i β => decide (i ∈ Z ∧ 0 < massAt st i β)) =
      Finset.univ.filter fun p : PortIdx T => portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p := by
  ext p; unfold selP; rw [Finset.mem_filter, Finset.mem_filter, decide_eq_true_eq, tilePortMass2_eq]

theorem step_records (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T) :
    StepRec T st (stepTileExec T A_pass ω st) (stepDel T ω st) := by
  unfold stepDel stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  swap
  · rw [dite_eq_right hk, dite_eq_right hk]; exact ⟨rfl, rfl⟩
  rw [dite_eq_left hk, dite_eq_left hk]
  by_cases h1 : st.stopped = true
  · rw [ite_eq_left h1, ite_eq_left h1]; exact ⟨rfl, rfl⟩
  rw [ite_eq_right h1, ite_eq_right h1]
  dsimp only
  by_cases h2 : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
  swap
  · rw [dite_eq_right h2, dite_eq_right h2]; exact ⟨rfl, rfl⟩
  rw [dite_eq_left h2, dite_eq_left h2]
  set x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'h2
  by_cases h3 : (st.curSt.site x).kind = .terminal
  · rw [ite_eq_left h3, ite_eq_left h3]; exact ⟨rfl, rfl⟩
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
  · rw [ite_eq_left h4, ite_eq_left h4]
    unfold StepRec; dsimp only; rw [selP_slot]; exact ⟨rfl, rfl⟩
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases h5 : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
  · rw [ite_eq_left h5, ite_eq_left h5]
    by_cases h6 : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) x).aborted = true
    · rw [ite_eq_left h6, ite_eq_left h6]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right h6, ite_eq_right h6]
      unfold StepRec; dsimp only; rw [selP_casc]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h5, ite_eq_right h5]
    unfold StepRec; dsimp only; rw [selP_slot]; exact ⟨rfl, rfl⟩

/-- Increment of `recJ` in a chart. -/
def chartJ (site : ι → Torus3D H.L) (bit : ι → Bool) (st st' : TileExecState P H T) :
    Option (Torus3D H.L → Bool → Bool) → Matrix ι ι ℂ
  | none => 0
  | some D => jInc site bit st st' (Finset.univ.filter fun a => D (site a) (bit a) = true)

/-- Increment of the raw Laplacian in a chart. -/
def chartR (site : ι → Torus3D H.L) (bit : ι → Bool) (st st' : TileExecState P H T) :
    Option (Torus3D H.L → Bool → Bool) → Matrix ι ι ℂ
  | none => 0
  | some D => lapM (lapInc site bit st st' (Finset.univ.filter fun a => D (site a) (bit a) = true))

omit [DecidableEq ι] in
lemma selP_chart (e : ι ≃ PortIdx T) (hs : ∀ a, portSite T (e a) = site a) (hb : ∀ a, portIsBit T (e a) = bit a)
    (D : Torus3D H.L → Bool → Bool) :
    (selP T D).map e.symm.toEmbedding = Finset.univ.filter fun a => D (site a) (bit a) = true := by
  ext a
  simp [selP, Finset.mem_map_equiv, hs, hb]

/-- **One step in a chart.**  `st'` may be any state that has the fields of the next state read here; for the
stored trial it is the next state with the stop flag cleared. -/
theorem stepRec_chart (e : ι ≃ PortIdx T) (hs : ∀ a, portSite T (e a) = site a)
    (hb : ∀ a, portIsBit T (e a) = bit a) {st st' : TileExecState P H T} {o : Option (Torus3D H.L → Bool → Bool)}
    (h : StepRec T st st' o) :
    st'.recJ.submatrix e e = st.recJ.submatrix e e + chartJ site bit st st' o ∧
      (rawL T st').submatrix e e = (rawL T st).submatrix e e + chartR site bit st st' o := by
  cases o with
  | none =>
    refine ⟨?_, ?_⟩
    · rw [h.1]; exact (add_zero _).symm
    · have h1 : rawL T st' = rawL T st := by unfold rawL; rw [h.2]
      rw [h1]; exact (add_zero _).symm
  | some D =>
    refine ⟨?_, ?_⟩
    · rw [h.1, Matrix.submatrix_add]
      change _ + (localJIncrement T st st' (selP T D)).submatrix e e = _
      rw [localJIncrement_chart e hs hb, selP_chart e hs hb]; rfl
    · obtain ⟨w, hw, hwe⟩ := lapInc_chart e hs hb st st' (selP T D)
      have h1 := rawL_rieszLMat T w
      dsimp only at h1
      have h2 : rawL T st' = rawL T st + lapC w := by
        unfold rawL
        dsimp only
        rw [h.2, hw, Matrix.mul_add, Matrix.add_mul, h1]
      have h3 : (lapC w).submatrix e e = lapM (lapInc site bit st st' ((selP T D).map e.symm.toEmbedding)) := by
        have h4 : (fun a b => w (e a) (e b)) = lapInc site bit st st' ((selP T D).map e.symm.toEmbedding) :=
          funext fun a => funext fun b => hwe a b
        rw [← h4]
        ext a b
        have h5 := congrFun (congrFun (graphLaplacian_chart e w) a) b
        rw [Matrix.submatrix_apply] at h5
        simp only [lapM, Matrix.of_apply]
        rw [← h5]; rfl
      rw [h2, Matrix.submatrix_add]
      change _ + (lapC w).submatrix e e = _
      rw [h3, selP_chart e hs hb]; rfl

/-- **One step of the stored trial in a chart.** -/
theorem step_chart (e : ι ≃ PortIdx T) (hs : ∀ a, portSite T (e a) = site a) (hb : ∀ a, portIsBit T (e a) = bit a)
    (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T) :
    let st' := OrdinaryTile.clearStop (stepTileExec T A_pass ω st)
    st'.recJ.submatrix e e = st.recJ.submatrix e e + chartJ site bit st st' (stepDel T ω st) ∧
      (rawL T st').submatrix e e = (rawL T st).submatrix e e + chartR site bit st st' (stepDel T ω st) := by
  intro st'
  refine stepRec_chart e hs hb ?_
  have h := step_records T A_pass ω st
  cases ho : stepDel T ω st with
  | none => rw [ho] at h; exact h
  | some D => rw [ho] at h; exact h

/-! ## The other fields -/

/-- The state without its port records. -/
def forget (st : TileExecState P H T) : TileExecState P H T := { st with recJ := 0, recL := 0 }

lemma advance_forget (A_pass : ℝ) (st pre : TileExecState P H T) (V V' : Finset (PortIdx T))
    (f : Torus3D H.L → Torus3D H.L → Bool) :
    forget (OrdinaryTile.clearStop (advanceTileRecords T A_pass st pre V f)) =
      forget (OrdinaryTile.clearStop (advanceTileRecords T A_pass (forget st) (forget pre) V' f)) := by
  unfold advanceTileRecords
  dsimp only [forget, OrdinaryTile.clearStop]
  rfl

/-- **The fields indexed by sites do not depend on the port records** in the stored trial. -/
theorem step_forget (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T) :
    forget (OrdinaryTile.clearStop (stepTileExec T A_pass ω st)) =
      forget (OrdinaryTile.clearStop (stepTileExec T A_pass ω (forget st))) := by
  obtain ⟨stepIdx, remSlots, curSt, portMass, sqrtA, savedSign, editedSet, cumDiagShift, fullG, marksSet,
    spatialAlarm, stopped, readCoords, recW, recU, recH, recS, recJ, recL, r1, r2, r3, r4⟩ := st
  change forget (clearStop (stepTileExec T A_pass ω _)) = forget (clearStop (stepTileExec T A_pass ω
    ⟨stepIdx, remSlots, curSt, portMass, sqrtA, savedSign, editedSet, cumDiagShift, fullG, marksSet,
    spatialAlarm, stopped, readCoords, recW, recU, recH, recS, 0, 0, r1, r2, r3, r4⟩))
  unfold stepTileExec
  dsimp only
  by_cases hk : stepIdx < T.numSlots
  swap
  · rw [dite_eq_right hk, dite_eq_right hk]; rfl
  rw [dite_eq_left hk, dite_eq_left hk]
  by_cases h1 : stopped = true
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : (omegaLehmer T ω ⟨stepIdx, hk⟩).val < remSlots.length
  swap
  · rw [dite_eq_right h2, dite_eq_right h2]; rfl
  rw [dite_eq_left h2, dite_eq_left h2]
  set x := remSlots[(omegaLehmer T ω ⟨stepIdx, hk⟩).val]'h2
  by_cases h3 : (curSt.site x).kind = .terminal
  · rw [ite_eq_left h3, ite_eq_left h3]; rfl
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : (curSt.site x).kind = .auxiliary ∨ T.allAux = true
  · rw [ite_eq_left h4, ite_eq_left h4]; exact advance_forget A_pass _ _ _ _ _
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases h5 : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
  · rw [ite_eq_left h5, ite_eq_left h5]
    by_cases h6 : (bfsCascade T.B_cap T.R0 (curSt.activeSet \ curSt.pendingSet) savedSign
        (omegaFinalSign T savedSign ω) x).aborted = true
    · rw [ite_eq_left h6, ite_eq_left h6]; rfl
    · rw [ite_eq_right h6, ite_eq_right h6]; exact advance_forget A_pass _ _ _ _ _
  · rw [ite_eq_right h5, ite_eq_right h5]; exact advance_forget A_pass _ _ _ _ _

/-! ## The whole trial -/

lemma stepDel_forget (ω : TileOmega P H T) (st : TileExecState P H T) :
    stepDel T ω (forget st) = stepDel T ω st := rfl

omit [Fintype ι] in
lemma chartJ_forget (st st' : TileExecState P H T) (o : Option (Torus3D H.L → Bool → Bool)) [Fintype ι] :
    chartJ site bit (forget st) (forget st') o = chartJ site bit st st' o := by cases o <;> rfl

omit [Fintype ι] in
lemma chartR_forget (st st' : TileExecState P H T) (o : Option (Torus3D H.L → Bool → Bool)) [Fintype ι] :
    chartR site bit (forget st) (forget st') o = chartR site bit st st' o := by cases o <;> rfl

/-- The stored trial with its port records erased after every step. -/
def siteRun (T : TileConfig P H s l) (B : Finset (Torus3D H.L)) (E : ℝ) (rec : Torus3D H.L → SiteData)
    (mass : Torus3D H.L → ℝ) (sgn : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T) :
    ℕ → TileExecState P H T
  | 0 => forget (GapLoc.locInit T B E rec mass sgn)
  | n + 1 => forget (OrdinaryTile.clearStop (stepTileExec T A_pass ω (siteRun T B E rec mass sgn A_pass ω n)))

/-- **The stored trial in a chart.**  No numbering occurs on the right sides. -/
theorem locRun_chart (e : ι ≃ PortIdx T) (hs : ∀ a, portSite T (e a) = site a)
    (hb : ∀ a, portIsBit T (e a) = bit a) (B : Finset (Torus3D H.L)) (E : ℝ) (rec : Torus3D H.L → SiteData)
    (mass : Torus3D H.L → ℝ) (sgn : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T) (n : ℕ) :
    let S := siteRun T B E rec mass sgn A_pass ω
    let st := GapLoc.locRun T B E rec mass sgn A_pass n ω
    forget st = S n ∧
      st.recJ.submatrix e e = ∑ i ∈ Finset.range n, chartJ site bit (S i) (S (i + 1)) (stepDel T ω (S i)) ∧
      (rawL T st).submatrix e e =
        ∑ i ∈ Finset.range n, chartR site bit (S i) (S (i + 1)) (stepDel T ω (S i)) := by
  intro S st
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, Finset.sum_range_zero]
    refine ⟨rfl, rfl, ?_⟩
    have h : rawL T st = 0 := by
      have h1 : st.recL = 0 := rfl
      unfold rawL
      dsimp only
      rw [h1, Matrix.mul_zero, Matrix.zero_mul]
    rw [h]; rfl
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    set u := GapLoc.locRun T B E rec mass sgn A_pass n ω
    have h4 : st = OrdinaryTile.clearStop (stepTileExec T A_pass ω u) := rfl
    have h5 : forget st = S (n + 1) := by
      rw [h4, step_forget, h1]; rfl
    obtain ⟨h6, h7⟩ := step_chart e hs hb A_pass ω u
    rw [← h4] at h6 h7
    refine ⟨h5, ?_, ?_⟩
    · rw [h6, h2, Finset.sum_range_succ, ← h5, ← h1, stepDel_forget, chartJ_forget]
    · rw [h7, h3, Finset.sum_range_succ, ← h5, ← h1, stepDel_forget, chartR_forget]

end Run

end

end Anderson3D.PrefixGreen
