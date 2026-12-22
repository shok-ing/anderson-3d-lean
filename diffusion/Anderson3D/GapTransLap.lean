import Anderson3D.GapTransForm
import Anderson3D.GapALRec

/-!
# Transfer stored → exact, 11b: the second record in the new Riesz basis

`convN` is not bounded uniformly in the size of the torus on all matrices (the mass of `gramT` tends to
zero), but it is on graph Laplacians with symmetric weights.

* `rieszN_le`: `‖rieszN T w‖ ≤ (2 + 32 D) ‖rieszLMat T w‖` for symmetric `w`, `D` the number of ports.
* `symS_run`: along the free runs of both states the inverse is symmetric and `recL` is `rieszLMat T w` with
  symmetric `w`; no bound and no invertibility of a deleted block is used.
* `recLN_sub_le`: the difference of the second records of the two runs.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open Anderson3D.GapAL
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {X δ A : ℝ}
  {B : Finset (Torus3D H.L)} {e0 h0 : TileExecState P H T}

/-! ## 1. The bound -/

/-- The square root of the Gram matrix of the tile is a contraction. -/
lemma rieszSqrt_le_one (T : TileConfig P H s l) :
    ‖rieszSqrt (localPortEnergyGram T.Q_0 (H.clock 0) T.t)
      (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1‖ ≤ 1 := by
  set M := localPortEnergyGram T.Q_0 (H.clock 0) T.t with hM
  have hdec := localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos
  set S := rieszSqrt M hdec.1 with hS
  set J := rieszInvSqrt M hdec.1 with hJ
  have h1 : S * J = 1 := rieszSqrt_mul_rieszInvSqrt _ _
  have h2 : J * S = 1 := rieszInvSqrt_mul_rieszSqrt _ _
  have h3 : J * M * J = 1 := rieszInvSqrt_mul_M_mul_rieszInvSqrt _ _
  have hSS : S * S = M := by
    calc S * S = S * (J * M * J) * S := by rw [h3, Matrix.mul_one]
      _ = (S * J) * M * (J * S) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  have hSh : Sᴴ = S := (rieszSqrt_isHermitian _ _).eq
  refine (opNormLe_iff_l2_opNorm_le _ zero_le_one).1 ((Traces.opNormLe_iff_sq _ zero_le_one).2 fun f => ?_)
  have h4 : ((Traces.vecNormSq (S *ᵥ f) : ℝ) : ℂ) = Traces.cInner f (M *ᵥ f) := by
    rw [← cInner_self, cInner_adj, hSh, Matrix.mulVec_mulVec, hSS]
  have h5 : Traces.vecNormSq (S *ᵥ f) = (Traces.cInner f (M *ᵥ f)).re := by rw [← h4, Complex.ofReal_re]
  have h6 := hdec.2.1 f 0
  rw [Matrix.mulVec_zero, sub_zero, Matrix.mulVec_zero] at h6
  have h7 : (Traces.cInner (0 : Fin T.Q_0.card → ℂ) 0).re = 0 := by simp [Traces.cInner]
  rw [h7, add_zero] at h6
  rw [h5, one_pow, one_mul]; exact h6

/-- The Laplacian is bounded by its image in the old basis. -/
lemma lapC_le (T : TileConfig P H s l) (w : PortIdx T → PortIdx T → ℝ) : ‖lapC w‖ ≤ ‖rieszLMat T w‖ := by
  have h1 := rawL_rieszLMat T w
  dsimp only at h1
  have h2 := rieszSqrt_le_one T
  rw [← h1]
  refine (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) h2 (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_)
  rw [mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) h2

/-- **The new basis on graph Laplacians**, uniformly in the torus. -/
theorem rieszN_le (T : TileConfig P H s l) {w : PortIdx T → PortIdx T → ℝ} (hsym : ∀ a b, w b a = w a b) :
    ‖rieszN T w‖ ≤ (2 + 32 * ((T.Q_0.card + T.Q_0.card : ℕ) : ℝ)) * ‖rieszLMat T w‖ := by
  have hb := tb_pos T
  have hb1 : H.clock 0 * T.t ≤ 1 := (mul_le_of_le_one_left T.t_pos.le (H.clock_le_one 0)).trans T.t_le_one
  have hn := norm_nonneg (rieszLMat T w)
  refine rieszN_opNorm_le_of_form T hsym (by positivity) fun f v => ?_
  set E := tEnergy T f v with hE
  have hE0 : 0 ≤ E := splitEnergy_nonneg _ hb f v
  obtain ⟨p1, -, p3⟩ := split_parts (portSite T) hb (le_refl (tEnergy T f v))
  rw [← hE] at p1 p3
  set c := v 0 with hc
  have h1 : (1 / 2 : ℝ) * ∑ a : PortIdx T, ∑ b : PortIdx T, w a b * ‖f a - f b‖ ^ 2 =
      (Traces.cInner (fun a => f a - c) (lapC w *ᵥ fun a => f a - c)).re := by
    rw [form_sub_const (lapC_isHermitian hsym) (lapC_one w), cInner_lapC hsym, Complex.ofReal_re]
  have h2 : Traces.vecNormSq (fun a => f a - c) ≤ (2 + 32 * ((T.Q_0.card + T.Q_0.card : ℕ) : ℝ)) * E := by
    have h3 : ∀ a : PortIdx T, ‖f a - c‖ ^ 2 ≤ 2 * ‖f a - v (portSite T a)‖ ^ 2 + 32 * E := fun a => by
      have h4 : ‖f a - c‖ ≤ ‖f a - v (portSite T a)‖ + ‖v (portSite T a) - c‖ := by
        rw [show f a - c = (f a - v (portSite T a)) + (v (portSite T a) - c) by ring]; exact norm_add_le _ _
      have h5 := p3 (portSite T a) 0
      have h6 : 16 * (H.clock 0 * T.t) * E ≤ 16 * E := by nlinarith
      nlinarith [sq_nonneg (‖f a - v (portSite T a)‖ - ‖v (portSite T a) - c‖), norm_nonneg (f a - c),
        norm_nonneg (f a - v (portSite T a)), norm_nonneg (v (portSite T a) - c)]
    calc Traces.vecNormSq (fun a => f a - c) = ∑ a : PortIdx T, ‖f a - c‖ ^ 2 := rfl
      _ ≤ ∑ a : PortIdx T, (2 * ‖f a - v (portSite T a)‖ ^ 2 + 32 * E) := Finset.sum_le_sum fun a _ => h3 a
      _ = 2 * Traces.vecNormSq (fun a => f a - v (portSite T a)) + ((T.Q_0.card + T.Q_0.card : ℕ) : ℝ) * (32 * E) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; rfl
      _ ≤ _ := by linarith
  rw [h1]
  have h7 : Traces.OpNormLe (lapC w) ‖rieszLMat T w‖ := (opNormLe_iff_l2_opNorm_le _ hn).2 (lapC_le T w)
  have h8 := Anderson3D.HeatScores.norm_cInner_mulVec_le h7 (fun a => f a - c) (fun a => f a - c)
  rw [mul_assoc, ← pow_two, Traces.vecNorm_sq] at h8
  refine (Complex.abs_re_le_norm _).trans (h8.trans ((mul_le_mul_of_nonneg_left h2 hn).trans_eq ?_))
  ring

/-! ## 2. The class of the records -/

/-- A graph Laplacian with symmetric weights in the old basis. -/
def LapS (T : TileConfig P H s l) (Y : Matrix (PortIdx T) (PortIdx T) ℂ) : Prop :=
  ∃ w : PortIdx T → PortIdx T → ℝ, (∀ a b, w b a = w a b) ∧ Y = rieszLMat T w

lemma LapS.zero : LapS T 0 := ⟨fun _ _ => 0, fun _ _ => rfl, (rieszLMat_zero T).symm⟩

lemma LapS.add {Y Z : Matrix (PortIdx T) (PortIdx T) ℂ} (hY : LapS T Y) (hZ : LapS T Z) : LapS T (Y + Z) := by
  obtain ⟨w, h1, rfl⟩ := hY
  obtain ⟨z, h2, rfl⟩ := hZ
  exact ⟨fun a b => w a b + z a b, fun a b => by dsimp only; rw [h1, h2], (rieszLMat_add T w z).symm⟩

lemma LapS.sub {Y Z : Matrix (PortIdx T) (PortIdx T) ℂ} (hY : LapS T Y) (hZ : LapS T Z) : LapS T (Y - Z) := by
  obtain ⟨w, h1, rfl⟩ := hY
  obtain ⟨z, h2, rfl⟩ := hZ
  exact ⟨fun a b => w a b - z a b, fun a b => by dsimp only; rw [h1, h2], (rieszLMat_sub T w z).symm⟩

/-- `convN` on this class. -/
theorem LapS.convN_le {Y : Matrix (PortIdx T) (PortIdx T) ℂ} (hY : LapS T Y) :
    ‖convN T Y‖ ≤ (2 + 32 * ((T.Q_0.card + T.Q_0.card : ℕ) : ℝ)) * ‖Y‖ := by
  obtain ⟨w, h1, rfl⟩ := hY
  rw [convN_rieszLMat]; exact rieszN_le T h1

lemma edgeW_symm {st : TileExecState P H T} (hG : st.fullGᵀ = st.fullG) (a b : PortIdx T) :
    edgeW T st b a = edgeW T st a b := by
  have hT : tilePortT T st b a = tilePortT T st a b := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hG) a) b
  unfold edgeW TrialUpdates.entryF
  rw [hT]; ring

/-- The increment of `recL` is in the class; the deleted block may be singular. -/
theorem lapS_inc {st st' : TileExecState P H T} (hG : st.fullGᵀ = st.fullG) (hG' : st'.fullGᵀ = st'.fullG)
    (V : Finset (PortIdx T)) : LapS T (localLIncrement T st st' V) := by
  have hw := edgeW_symm hG
  have hw' := edgeW_symm hG'
  have hD : (dVV T st V)ᵀ = dVV T st V := by
    ext u v
    rw [Matrix.transpose_apply]
    unfold dVV TrialUpdates.graphLaplacian
    by_cases h : u.1 = v.1
    · rw [h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, hw u.1 v.1]
  have hDi : ∀ u v, (dVV T st V)⁻¹ v u = (dVV T st V)⁻¹ u v := fun u v => by
    have h1 := Matrix.transpose_nonsing_inv (dVV T st V)
    rw [hD] at h1
    exact congrFun (congrFun h1 u) v
  refine ⟨fun a b => if 0 < tilePortMass2 T st' a ∧ 0 < tilePortMass2 T st' b ∧ a ∉ V ∧ b ∉ V then
      (if 0 < tilePortMass2 T st' a ∧ 0 < tilePortMass2 T st' b ∧ a ∉ V ∧ b ∉ V then edgeW T st' a b else 0) -
        edgeW T st a b - ∑ u : {v // v ∈ V}, ∑ v : {v // v ∈ V},
          edgeW T st a u.1 * (dVV T st V)⁻¹ u v * edgeW T st v.1 b
    else 0, fun a b => ?_, rfl⟩
  dsimp only
  by_cases hc : 0 < tilePortMass2 T st' a ∧ 0 < tilePortMass2 T st' b ∧ a ∉ V ∧ b ∉ V
  · have hc' : 0 < tilePortMass2 T st' b ∧ 0 < tilePortMass2 T st' a ∧ b ∉ V ∧ a ∉ V :=
      ⟨hc.2.1, hc.1, hc.2.2.2, hc.2.2.1⟩
    rw [ite_eq_left hc', ite_eq_left hc', ite_eq_left hc, ite_eq_left hc, hw' a b, hw a b, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hDi u v, hw u.1 a, hw b v.1]; ring
  · have hc' : ¬ (0 < tilePortMass2 T st' b ∧ 0 < tilePortMass2 T st' a ∧ b ∉ V ∧ a ∉ V) := fun h =>
      hc ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
    rw [ite_eq_right hc, ite_eq_right hc']

/-- The updated inverse is symmetric, also for a singular block. -/
lemma woodbury_symm {L : ℕ} [NeZero L] {G : Matrix (Torus3D L) (Torus3D L) ℂ} (hG : Gᵀ = G)
    (Z : Finset (Torus3D L)) (d : Torus3D L → ℂ) : (woodburyUpdateRes G Z d)ᵀ = woodburyUpdateRes G Z d := by
  let g : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := fun a b => G a.1 b.1
  let D : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := Matrix.diagonal fun a => d a.1
  by_cases h : IsUnit (1 + g * D).det
  · exact woodburyUpdateRes_transpose G hG Z d (Matrix.mul_nonsing_inv _ h)
  · have h1 : woodburyUpdateRes G Z d = G := by
      unfold woodburyUpdateRes
      dsimp only
      have h0 : (1 + g * D)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ h
      ext i j
      change G i j - ∑ a : {z // z ∈ Z}, ∑ b : {z // z ∈ Z}, G i a.1 * (D * (1 + g * D)⁻¹) a b * G b.1 j = G i j
      rw [h0, Matrix.mul_zero]
      simp
    rw [h1, hG]

/-- State with symmetric inverse and `recL` in the class. -/
structure SymS (T : TileConfig P H s l) (st : TileExecState P H T) : Prop where
  G : st.fullGᵀ = st.fullG
  L : LapS T st.recL

lemma SymS.edit {e pe e' : TileExecState P H T} (h : SymS T e) {V : Finset (PortIdx T)}
    {f : Torus3D H.L → Torus3D H.L → Bool} {Z : Finset (Torus3D H.L)} {d : Torus3D H.L → ℂ}
    (he : e' = clearStop (advanceTileRecords T A e pe V f)) (hG : pe.fullG = woodburyUpdateRes e.fullG Z d) :
    SymS T e' := by
  have g1 : e'.fullG = pe.fullG := by subst he; rfl
  have g2 : e'.recL = e.recL + localLIncrement T e e' V := by subst he; rfl
  have g3 : e'.fullGᵀ = e'.fullG := by rw [g1, hG]; exact woodbury_symm h.G Z d
  exact ⟨g3, by rw [g2]; exact h.L.add (lapS_inc h.G g3 V)⟩

/-- **Along both free runs**, at every prefix without spatial alarm. -/
theorem symS_run (E : EntD T X δ B e0 h0) (he : SymS T e0) (hh : SymS T h0) (ω : TileOmega P H T) {k : ℕ}
    (hk : k ≤ T.numSlots) (hal : (iterFree T A ω e0 k).spatialAlarm = false) :
    SymS T (iterFree T A ω e0 k) ∧ SymS T (iterFree T A ω h0 k) := by
  induction k with
  | zero => exact ⟨he, hh⟩
  | succ k ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) (alarm_mono (A := A) ω (by rw [E.stE, E.alE]) (Nat.le_succ k) hal)
    cases step_at (A := A) E ω hk hal with
    | quiet c rd rd' he' hh' => rw [he', hh']; exact ⟨⟨i1.G, i1.L⟩, ⟨i2.G, i2.L⟩⟩
    | edit V f pe ph Z dE dH he' hh' gE gH zE zH edE edH cE cH zA vA zC =>
      exact ⟨i1.edit he' gE, i2.edit hh' gH⟩

/-- **Difference of the second records.** -/
theorem recLN_sub_le {e h : TileExecState P H T} (he : SymS T e) (hh : SymS T h) :
    ‖recLN T e - recLN T h‖ ≤ (2 + 32 * ((T.Q_0.card + T.Q_0.card : ℕ) : ℝ)) * ‖e.recL - h.recL‖ := by
  unfold recLN
  rw [← convN_sub]; exact (he.L.sub hh.L).convN_le

end

end Anderson3D.GapTrans
