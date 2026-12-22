import Anderson3D.GapALDual
import Anderson3D.TileMatrixMomentsLBase

/-!
# Part A, channel `L` in the potential norm: the second record

The run of a tile and its stopping rule are not changed. For a state `st`, `recLN T st` is the
record `st.recL` conjugated from the Riesz basis of the old Gram matrix `localPortEnergyGram` to
the basis of the new one, so it is the same raw Laplacian in the potential norm.


* `LNGood T st`: the second record is below the threshold `(1/4) t^{a_*/2}`.
* `prefixGood T run k`: the run is not stopped at `k` and the second record has been below its
  threshold at every prefix `j ≤ k`. The new broad comparison `BroadN` is needed at these only.
* `rawForm_le_of_good`: at a good state the raw form of the record is bounded by the massless energy.
-/

namespace Anderson3D.GapAL

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

/-! ### Graph Laplacian forms -/

/-- Complex matrix of a graph Laplacian. -/
def lapC {D : ℕ} (w : Fin D → Fin D → ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun a b => ((TrialUpdates.graphLaplacian w a b : ℝ) : ℂ)

lemma lapC_mulVec {D : ℕ} (w : Fin D → Fin D → ℝ) (f : Fin D → ℂ) (a : Fin D) :
    (lapC w *ᵥ f) a = ∑ b : Fin D, (w a b : ℂ) * (f a - f b) := graphLaplacian_mulVec_eq w f a

lemma lapC_one {D : ℕ} (w : Fin D → Fin D → ℝ) : lapC w *ᵥ (fun _ => 1) = 0 := by
  funext a; rw [lapC_mulVec]; simp

lemma lapC_isHermitian {D : ℕ} {w : Fin D → Fin D → ℝ} (hsym : ∀ a b, w b a = w a b) :
    (lapC w)ᴴ = lapC w := by
  ext a b
  simp only [lapC, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
  congr 1; unfold TrialUpdates.graphLaplacian
  by_cases h : b = a
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), hsym a b]

/-- Form of a graph Laplacian. -/
lemma cInner_lapC {D : ℕ} {w : Fin D → Fin D → ℝ} (hsym : ∀ a b, w b a = w a b) (f : Fin D → ℂ) :
    Traces.cInner f (lapC w *ᵥ f) =
      (((1 / 2 : ℝ) * ∑ a : Fin D, ∑ b : Fin D, w a b * ‖f a - f b‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : Traces.cInner f (lapC w *ᵥ f) =
      ∑ a : Fin D, ∑ b : Fin D, (w a b : ℂ) * (star (f a) * (f a - f b)) := by
    unfold Traces.cInner
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [lapC_mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : Traces.cInner f (lapC w *ᵥ f) =
      ∑ a : Fin D, ∑ b : Fin D, (w a b : ℂ) * (star (f b) * (f b - f a)) := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hsym a b]
  have h3 : Traces.cInner f (lapC w *ᵥ f) + Traces.cInner f (lapC w *ᵥ f) =
      ∑ a : Fin D, ∑ b : Fin D, (w a b : ℂ) * ((‖f a - f b‖ : ℂ) ^ 2) := by
    conv_lhs => rw [h1]
    rw [← h1]
    conv_lhs => arg 1; rw [h1]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Complex.conj_mul', map_sub]; simp only [Complex.star_def]; ring
  push_cast
  linear_combination (1 / 2 : ℂ) * h3

/-- Neutrality of `∑_b w_{ab} (f_a - f_b)`. -/
lemma sum_lapC_mulVec {D : ℕ} {w : Fin D → Fin D → ℝ} (hsym : ∀ a b, w b a = w a b)
    (f : Fin D → ℂ) : ∑ a : Fin D, (lapC w *ᵥ f) a = 0 := by
  have h1 := cInner_adj (lapC w) (fun _ => (1 : ℂ)) f
  rw [lapC_isHermitian hsym, lapC_one] at h1
  have h2 : Traces.cInner (0 : Fin D → ℂ) f = 0 := by simp [Traces.cInner]
  rw [h2] at h1
  simpa [Traces.cInner] using h1.symm

/-! ### The tile level -/

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

lemma tb_pos (T : TileConfig P H s l) : 0 < H.clock 0 * T.t := mul_pos (H.clock_pos 0) T.t_pos

/-- Massless energy of a splitting on the ports of a tile. -/
abbrev tEnergy (T : TileConfig P H s l) (f : PortIdx T → ℂ) (v : Torus3D H.L → ℂ) : ℝ :=
  splitEnergy (portSite T) (H.clock 0 * T.t) f v

/-- `invT` for the ports of a tile. -/
def tInv (T : TileConfig P H s l) : Matrix (PortIdx T) (PortIdx T) ℂ := invT (portSite T) (tb_pos T)

lemma tInv_isHermitian (T : TileConfig P H s l) : (tInv T)ᴴ = tInv T := invT_isHermitian _ _

/-- Graph Laplacian in the new Riesz basis; replaces `rieszLMat`. -/
def rieszN (T : TileConfig P H s l) (w : PortIdx T → PortIdx T → ℝ) :
    Matrix (PortIdx T) (PortIdx T) ℂ := tInv T * lapC w * tInv T

/-- Change of the Riesz basis, from the old Gram matrix to the new one. -/
def convN (T : TileConfig P H s l) (X : Matrix (PortIdx T) (PortIdx T) ℂ) :
    Matrix (PortIdx T) (PortIdx T) ℂ :=
  let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
  let S := rieszSqrt (localPortEnergyGram T.Q_0 (H.clock 0) T.t) hM
  tInv T * (S * X * S) * tInv T

private lemma conj_cancel {D : ℕ} {S I : Matrix (Fin D) (Fin D) ℂ} (h1 : S * I = 1)
    (h2 : I * S = 1) (A : Matrix (Fin D) (Fin D) ℂ) : S * (I * A * I) * S = A := by
  calc S * (I * A * I) * S = (S * I) * A * (I * S) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

lemma rawL_rieszLMat (T : TileConfig P H s l) (w : PortIdx T → PortIdx T → ℝ) :
    let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
    let S := rieszSqrt (localPortEnergyGram T.Q_0 (H.clock 0) T.t) hM
    S * rieszLMat T w * S = lapC w :=
  conj_cancel (rieszSqrt_mul_rieszInvSqrt _ _) (rieszInvSqrt_mul_rieszSqrt _ _) (lapC w)

lemma convN_rieszLMat (T : TileConfig P H s l) (w : PortIdx T → PortIdx T → ℝ) :
    convN T (rieszLMat T w) = rieszN T w :=
  congrArg (fun X => tInv T * X * tInv T) (rawL_rieszLMat T w)

/-- `convN` as a real linear map. -/
def convNL (T : TileConfig P H s l) :
    Matrix (PortIdx T) (PortIdx T) ℂ →ₗ[ℝ] Matrix (PortIdx T) (PortIdx T) ℂ where
  toFun := convN T
  map_add' X Y := by unfold convN; simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by unfold convN; simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

lemma convNL_apply (T : TileConfig P H s l) (X : Matrix (PortIdx T) (PortIdx T) ℂ) :
    convNL T X = convN T X := rfl

lemma convN_zero (T : TileConfig P H s l) : convN T 0 = 0 := map_zero (convNL T)
lemma convN_add (T : TileConfig P H s l) (X Y : Matrix (PortIdx T) (PortIdx T) ℂ) :
    convN T (X + Y) = convN T X + convN T Y := map_add (convNL T) X Y
lemma convN_sub (T : TileConfig P H s l) (X Y : Matrix (PortIdx T) (PortIdx T) ℂ) :
    convN T (X - Y) = convN T X - convN T Y := map_sub (convNL T) X Y
lemma convN_smul (T : TileConfig P H s l) (c : ℝ) (X : Matrix (PortIdx T) (PortIdx T) ℂ) :
    convN T (c • X) = c • convN T X := map_smul (convNL T) c X
lemma convN_sum {ι : Type*} (T : TileConfig P H s l) (S : Finset ι)
    (X : ι → Matrix (PortIdx T) (PortIdx T) ℂ) :
    convN T (∑ i ∈ S, X i) = ∑ i ∈ S, convN T (X i) := map_sum (convNL T) X S

lemma convN_isHermitian (T : TileConfig P H s l) {X : Matrix (PortIdx T) (PortIdx T) ℂ}
    (hX : Xᴴ = X) : (convN T X)ᴴ = convN T X := by
  unfold convN
  simp only [Matrix.conjTranspose_mul, tInv_isHermitian, hX, (rieszSqrt_isHermitian _ _).eq,
    Matrix.mul_assoc]

lemma rieszN_isHermitian (T : TileConfig P H s l) {w : PortIdx T → PortIdx T → ℝ}
    (hsym : ∀ a b, w b a = w a b) : (rieszN T w)ᴴ = rieszN T w := by
  unfold rieszN
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, tInv_isHermitian, lapC_isHermitian hsym,
    Matrix.mul_assoc]

lemma rieszN_zero (T : TileConfig P H s l) : rieszN T (fun _ _ => 0) = 0 := by
  rw [← convN_rieszLMat, rieszLMat_zero, convN_zero]
lemma rieszN_add (T : TileConfig P H s l) (w1 w2 : PortIdx T → PortIdx T → ℝ) :
    rieszN T (fun a b => w1 a b + w2 a b) = rieszN T w1 + rieszN T w2 := by
  simp only [← convN_rieszLMat, rieszLMat_add, convN_add]
lemma rieszN_sub (T : TileConfig P H s l) (w1 w2 : PortIdx T → PortIdx T → ℝ) :
    rieszN T (fun a b => w1 a b - w2 a b) = rieszN T w1 - rieszN T w2 := by
  simp only [← convN_rieszLMat, rieszLMat_sub, convN_sub]
lemma rieszN_smul (T : TileConfig P H s l) (c : ℝ) (w : PortIdx T → PortIdx T → ℝ) :
    rieszN T (fun a b => c * w a b) = c • rieszN T w := by
  simp only [← convN_rieszLMat, rieszLMat_smul, convN_smul]
lemma rieszN_sum {ι : Type*} (T : TileConfig P H s l) (S : Finset ι)
    (w : ι → PortIdx T → PortIdx T → ℝ) :
    rieszN T (fun a b => ∑ i ∈ S, w i a b) = ∑ i ∈ S, rieszN T (w i) := by
  simp only [← convN_rieszLMat, rieszLMat_sum, convN_sum]

/-- The new broad comparison: port energy against the massless energy of every splitting. -/
def BroadN (T : TileConfig P H s l) (C_pre : ℝ) (st : TileExecState P H T) : Prop :=
  ∀ (f : PortIdx T → ℂ) (v : Torus3D H.L → ℂ),
    TrialUpdates.portDirichlet (tilePortP T st) (TrialUpdates.entryF (tilePortT T st)) f ≤
      C_pre * tEnergy T f v

/-- **Form to norm.** -/
theorem rieszN_opNorm_le_of_form (T : TileConfig P H s l) {w : PortIdx T → PortIdx T → ℝ}
    (hsym : ∀ a b, w b a = w a b) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (f : PortIdx T → ℂ) (v : Torus3D H.L → ℂ),
      |(1 / 2 : ℝ) * ∑ a : PortIdx T, ∑ b : PortIdx T, w a b * ‖f a - f b‖ ^ 2| ≤
        B * tEnergy T f v) :
    ‖rieszN T w‖ ≤ B := by
  refine (opNormLe_iff_l2_opNorm_le _ hB).mp
    (opNormLe_of_herm_quadForm (rieszN_isHermitian T hsym) hB fun u => ?_)
  obtain ⟨v, hv⟩ := invT_split (portSite T) (tb_pos T) u
  have h1 : Traces.cInner u (rieszN T w *ᵥ u) =
      Traces.cInner (tInv T *ᵥ u) (lapC w *ᵥ (tInv T *ᵥ u)) := by
    rw [cInner_adj, tInv_isHermitian, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, rieszN,
      Matrix.mul_assoc]
  rw [h1, cInner_lapC hsym, Complex.ofReal_re]
  exact (h _ v).trans (mul_le_mul_of_nonneg_left hv hB)

/-- **Dual norm bound** on the ports of a tile. -/
theorem tInv_dual_sq_le (T : TileConfig P H s l) (g : PortIdx T → ℂ) (hg : ∑ a, g a = 0) :
    Traces.vecNormSq (tInv T *ᵥ g) ≤
      2 * (Traces.vecNormSq g + 8 * T.t * (Traces.vecNorm g) ^ (2 / 3 : ℝ) *
        (TrialUpdates.vecL1Norm g) ^ (4 / 3 : ℝ)) :=
  invT_dual_sq_le (portSite T) (portSite_fiber_card_le_two T) (H.clock_pos 0) (H.clock_le_one 0)
    T.t_pos (tb_pos T) g hg

/-- A graph Laplacian in the new basis, applied to a vector. -/
theorem rieszN_mulVec_sq_le (T : TileConfig P H s l) {w : PortIdx T → PortIdx T → ℝ}
    (hsym : ∀ a b, w b a = w a b) (u : PortIdx T → ℂ) :
    let f := tInv T *ᵥ u
    let g : PortIdx T → ℂ := fun a => ∑ j : PortIdx T, (w a j : ℂ) * (f a - f j)
    Traces.vecNormSq (rieszN T w *ᵥ u) ≤
      2 * (Traces.vecNormSq g + 8 * T.t * (Traces.vecNorm g) ^ (2 / 3 : ℝ) *
        (TrialUpdates.vecL1Norm g) ^ (4 / 3 : ℝ)) := by
  intro f g
  have h1 : rieszN T w *ᵥ u = tInv T *ᵥ g := by
    have h2 : g = lapC w *ᵥ f := funext fun a => (lapC_mulVec w f a).symm
    rw [h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, rieszN]
  have h3 : ∑ a, g a = 0 := by
    have h4 := sum_lapC_mulVec hsym f
    simpa only [lapC_mulVec] using h4
  rw [h1]
  exact tInv_dual_sq_le T g h3

/-! ### The second record -/

/-- The second record: the raw matrix of `recL` in the new Riesz basis. -/
def recLN (T : TileConfig P H s l) (st : TileExecState P H T) : Matrix (PortIdx T) (PortIdx T) ℂ :=
  convN T st.recL

/-- The raw matrix of the record. -/
def rawL (T : TileConfig P H s l) (st : TileExecState P H T) : Matrix (PortIdx T) (PortIdx T) ℂ :=
  let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
  let S := rieszSqrt (localPortEnergyGram T.Q_0 (H.clock 0) T.t) hM
  S * st.recL * S

lemma recLN_eq (T : TileConfig P H s l) (st : TileExecState P H T) :
    recLN T st = tInv T * rawL T st * tInv T := rfl

/-- The second record is below its threshold (the same one as for `recL`). -/
def LNGood (T : TileConfig P H s l) (st : TileExecState P H T) : Prop :=
  ‖recLN T st‖ < (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2)

/-- The run is not stopped at `k` and the second record was below its threshold up to `k`. -/
def prefixGood (T : TileConfig P H s l) (run : ℕ → TileExecState P H T) (k : ℕ) : Prop :=
  (run k).stopped = false ∧ ∀ j ≤ k, LNGood T (run j)

/-- The raw matrix is Hermitian and kills constants. -/
def RawLap (T : TileConfig P H s l) (st : TileExecState P H T) : Prop :=
  (rawL T st)ᴴ = rawL T st ∧ rawL T st *ᵥ (fun _ => 1) = 0

/-- **Form bound at a good state**, for every `f` on the ports and every `v` on the torus. -/
theorem rawForm_le_of_good (T : TileConfig P H s l) {st : TileExecState P H T}
    (hraw : RawLap T st) (hgood : LNGood T st) (f : PortIdx T → ℂ) (v : Torus3D H.L → ℂ) :
    |(Traces.cInner f (rawL T st *ᵥ f)).re| ≤
      (1 / 2 : ℝ) * T.t ^ (Freedman.aStarPar / 2) * tEnergy T f v := by
  have h := form_le_of_opNorm (portSite T) (tb_pos T) hraw.1 hraw.2
    (δ := (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2))
    (mul_nonneg (by norm_num) (Real.rpow_nonneg T.t_pos.le _)) hgood.le f v
  linarith

private lemma pred_dite {α : Type*} (Q : α → Prop) {c : Prop} [Decidable c] {x : c → α}
    {y : ¬c → α} (h1 : ∀ h, Q (x h)) (h2 : ∀ h, Q (y h)) : Q (dite c x y) := by
  by_cases h : c
  · rw [dite_eq_left h]; exact h1 h
  · rw [dite_eq_right h]; exact h2 h

private lemma pred_ite {α : Type*} (Q : α → Prop) {c : Prop} [Decidable c] {x y : α}
    (h1 : Q x) (h2 : Q y) : Q (ite c x y) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact h1
  · rw [ite_eq_right h]; exact h2

/-- One step adds a graph Laplacian to the raw matrix. -/
lemma step_recL_cases (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) :
    ∃ w : PortIdx T → PortIdx T → ℝ, (stepTileExec T A_pass ω st).recL = st.recL + rieszLMat T w := by
  have h0 : st.recL = st.recL + rieszLMat T (fun _ _ => 0) := by rw [rieszLMat_zero, add_zero]
  let Q : TileExecState P H T → Prop := fun st' => ∃ w, st'.recL = st.recL + rieszLMat T w
  change Q (stepTileExec T A_pass ω st)
  unfold stepTileExec
  refine pred_dite Q (fun hk => pred_ite Q ⟨_, h0⟩ (pred_dite Q (fun hrem => pred_ite Q ⟨_, h0⟩
    (pred_ite Q ⟨_, rfl⟩ (pred_ite Q (pred_ite Q ⟨_, h0⟩ ⟨_, rfl⟩) ⟨_, rfl⟩))) fun _ => ⟨_, h0⟩))
    fun _ => ⟨_, h0⟩

/-- One step in terms of the raw matrix. -/
lemma step_rawL_cases (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) :
    ∃ w : PortIdx T → PortIdx T → ℝ, rawL T (stepTileExec T A_pass ω st) = rawL T st + lapC w := by
  obtain ⟨w, hw⟩ := step_recL_cases T A_pass ω st
  refine ⟨w, ?_⟩
  have h1 := rawL_rieszLMat T w
  dsimp only at h1
  unfold rawL
  dsimp only
  rw [hw, Matrix.mul_add, Matrix.add_mul, h1]

/-- `RawLap` along a sequence of states whose records advance by `stepTileExec`. Only the field
`recL` is compared, so steps that clear the `stopped` flag are included. -/
theorem rawLap_run_of_recL (T : TileConfig P H s l) (A_pass : ℝ)
    (run : ℕ → TileExecState P H T) (h0 : (run 0).recL = 0)
    (hstep : ∀ j, ∃ ω : TileOmega P H T, (run (j + 1)).recL = (stepTileExec T A_pass ω (run j)).recL)
    (k : ℕ) (hherm : (run k).recLᴴ = (run k).recL) : RawLap T (run k) := by
  refine ⟨?_, ?_⟩
  · unfold rawL
    simp only [Matrix.conjTranspose_mul, hherm, (rieszSqrt_isHermitian _ _).eq, Matrix.mul_assoc]
  · clear hherm
    induction k with
    | zero => unfold rawL; dsimp only; rw [h0]; simp
    | succ j ih =>
      obtain ⟨ω, hω⟩ := hstep j
      obtain ⟨w, hw⟩ := step_rawL_cases T A_pass ω (run j)
      have h1 : rawL T (run (j + 1)) = rawL T (stepTileExec T A_pass ω (run j)) := by
        unfold rawL; dsimp only; rw [hω]
      rw [h1, hw, Matrix.add_mulVec, ih, lapC_one, add_zero]

/-- `RawLap` along a run, from the Hermitian property of the record. -/
theorem rawLap_run (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (run : ℕ → TileExecState P H T) (h0 : (run 0).recL = 0)
    (hstep : ∀ j, run (j + 1) = stepTileExec T A_pass ω (run j)) (k : ℕ)
    (hherm : (run k).recLᴴ = (run k).recL) : RawLap T (run k) :=
  rawLap_run_of_recL T A_pass run h0 (fun j => ⟨ω, by rw [hstep j]⟩) k hherm

end

end Anderson3D.GapAL
