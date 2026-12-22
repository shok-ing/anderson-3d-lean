import Anderson3D.GapTransForm
import Anderson3D.GapTransLap
import Anderson3D.GapAPassRun

/-!
# Transfer stored → exact, 12: all records along the two runs

`rec_step`: one common step changes the difference of every record by at most `X^3800 δ`.
`rec_run`: at a prefix without alarm at which the divisors and the deleted blocks are under control, all
records of the two runs differ by at most `X^3841 δ`.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {X δ A : ℝ}
  {B R : Finset (Torus3D H.L)} {e0 h0 e h e' h' : TileExecState P H T}

/-- Deleted blocks invertible with polynomially bounded inverses. -/
structure BlkOK (T : TileConfig P H s l) (X : ℝ) (st : TileExecState P H T) (V : Finset (PortIdx T)) : Prop where
  kU : IsUnit (kVV T st V).det
  kB : Traces.OpNormLe (kVV T st V)⁻¹ 2
  dU : IsUnit (dVV T st V).det
  dB : ∀ i j, |(dVV T st V)⁻¹ i j| ≤ X ^ 20

/-- Fixed data of the tile: weights and changes of basis are at most polynomial. -/
structure FixOK (T : TileConfig P H s l) (X : ℝ) : Prop where
  wtT : ∀ i ∈ T.Q_test, ∀ j ∈ T.Q_test, |torusSpatialWeight H.L i j| ≤ X ^ 50
  wtK : ∀ i ∈ T.K_0, ∀ j ∈ T.K_0, |torusSpatialWeight H.L i j| ≤ X ^ 50
  gS : Traces.OpNormLe (gramS T) (X ^ 100)

/-- All records within `η`. -/
structure RecN (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (η : ℝ) (e h : TileExecState P H T) : Prop where
  W : ∀ i ∈ T.Q_test, ∀ j ∈ T.Q_test, ‖e.recW i j - h.recW i j‖ ≤ η
  U : ∀ i ∈ T.Q_test, ‖e.recU i - h.recU i‖ ≤ η
  H4 : ∀ i ∈ T.Q_test, |e.recH i - h.recH i| ≤ η
  S : ∀ i ∈ T.Q_test, |e.recS i - h.recS i| ≤ η
  J : ‖e.recJ - h.recJ‖ ≤ η
  Lf : ‖e.recL - h.recL‖ ≤ η
  passU : ∀ i ∈ K, ∀ j ∈ K, ‖e.recPassUnw i j - h.recPassUnw i j‖ ≤ η
  passW : ∀ i ∈ K, ∀ j ∈ K, ‖e.recPassWtd i j - h.recPassWtd i j‖ ≤ η

lemma add_sub_le {E : Type*} [SeminormedAddCommGroup E] {a b x y : E} {η ν : ℝ} (h1 : ‖a - b‖ ≤ η)
    (h2 : ‖x - y‖ ≤ ν) : ‖(a + x) - (b + y)‖ ≤ η + ν := by
  rw [add_sub_add_comm]; exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Difference of two increments of close quantities. -/
lemma inc_le {E : Type*} [SeminormedAddCommGroup E] {a a' b b' : E} {n : ℕ} (hX : 2 ≤ X) (hδ : 0 ≤ δ)
    (h1 : ‖a - b‖ ≤ X ^ n * δ) (h2 : ‖a' - b'‖ ≤ X ^ n * δ) :
    ‖(a' - a) - (b' - b)‖ ≤ X ^ (n + 1) * δ := by
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add h2 h1).trans ?_)
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (two_mul_pow_le hX n) hδ

/-- **One common step.** -/
theorem rec_step (F : FixOK T X) (Q : Pre T X δ B R e0 h0 e h) (Q' : Pre T X δ B R e0 h0 e' h')
    (hact : e'.curSt.activeSet ⊆ e.curSt.activeSet) {V : Finset (PortIdx T)}
    {f : Torus3D H.L → Torus3D H.L → Bool} {pe ph : TileExecState P H T}
    (he : e' = clearStop (advanceTileRecords T A e pe V f)) (hh : h' = clearStop (advanceTileRecords T A h ph V f))
    (hV : BlkOK T X e V) {η : ℝ} (hR : RecN T (T.K_0 ∩ e0.curSt.activeSet) η e h) :
    RecN T (T.K_0 ∩ e0.curSt.activeSet) (η + X ^ 3800 * δ) e' h' := by
  have hX := Q.hX
  have hδ := Q.hδ
  have up : ∀ {n : ℕ} {x : ℝ}, n ≤ 3800 → x ≤ X ^ n * δ → x ≤ X ^ 3800 * δ := fun hn hx =>
    hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_X hX hn) hδ)
  have z0 : (0 : ℝ) ≤ X ^ 3800 * δ := mul_nonneg (by linarith [one_le_pow_X hX 3800]) hδ
  have QB : ∀ {i}, i ∈ T.Q_test → i ∈ B := fun hi => Q.Gn.QB (T.htest_sub_Q0 hi)
  have wm : ∀ {w : ℝ} {z : ℂ} {n : ℕ}, |w| ≤ X ^ 50 → ‖z‖ ≤ X ^ n * δ → 50 + n ≤ 3800 → ‖(w : ℂ) * z‖ ≤ X ^ 3800 * δ := by
    intro w z n hw hz hn
    refine up hn ?_
    rw [norm_mul, Complex.norm_real, pow_add, mul_assoc]
    exact mul_le_mul hw hz (norm_nonneg _) (by linarith [one_le_pow_X hX 50])
  have W1 : ∀ i j, e'.recW i j = e.recW i j + (if i ∈ e'.curSt.activeSet ∧ j ∈ e'.curSt.activeSet then
      ((torusSpatialWeight H.L i j : ℝ) : ℂ) * (tilePhysW T e' i j - tilePhysW T e i j) else 0) := by subst he; exact fun _ _ => rfl
  have W2 : ∀ i j, h'.recW i j = h.recW i j + (if i ∈ h'.curSt.activeSet ∧ j ∈ h'.curSt.activeSet then
      ((torusSpatialWeight H.L i j : ℝ) : ℂ) * (tilePhysW T h' i j - tilePhysW T h i j) else 0) := by subst hh; exact fun _ _ => rfl
  have U1 : ∀ i, e'.recU i = e.recU i + (if i ∈ e'.curSt.activeSet then tileDiagU T e' i - tileDiagU T e i else 0) := by
    subst he; exact fun _ => rfl
  have U2 : ∀ i, h'.recU i = h.recU i + (if i ∈ h'.curSt.activeSet then tileDiagU T h' i - tileDiagU T h i else 0) := by
    subst hh; exact fun _ => rfl
  have H1 : ∀ i, e'.recH i = e.recH i + (if i ∈ e'.curSt.activeSet then
      TrialUpdates.rowFourthSumH (tilePhysH T e') i - TrialUpdates.rowFourthSumH (tilePhysH T e) i else 0) := by
    subst he; exact fun _ => rfl
  have H2 : ∀ i, h'.recH i = h.recH i + (if i ∈ h'.curSt.activeSet then
      TrialUpdates.rowFourthSumH (tilePhysH T h') i - TrialUpdates.rowFourthSumH (tilePhysH T h) i else 0) := by
    subst hh; exact fun _ => rfl
  have S1 : ∀ i, e'.recS i = e.recS i + (if i ∈ e'.curSt.activeSet then
      TrialUpdates.weightedDefectS (tilePhysH T e') (tileDiagU T e') i -
        TrialUpdates.weightedDefectS (tilePhysH T e) (tileDiagU T e) i else 0) := by subst he; exact fun _ => rfl
  have S2 : ∀ i, h'.recS i = h.recS i + (if i ∈ h'.curSt.activeSet then
      TrialUpdates.weightedDefectS (tilePhysH T h') (tileDiagU T h') i -
        TrialUpdates.weightedDefectS (tilePhysH T h) (tileDiagU T h) i else 0) := by subst hh; exact fun _ => rfl
  have J1 : e'.recJ = e.recJ + localJIncrement T e e' V := by subst he; rfl
  have J2 : h'.recJ = h.recJ + localJIncrement T h h' V := by subst hh; rfl
  have L1 : e'.recL = e.recL + localLIncrement T e e' V := by subst he; rfl
  have L2 : h'.recL = h.recL + localLIncrement T h h' V := by subst hh; rfl
  have P1 : ∀ i j, e'.recPassUnw i j = e.recPassUnw i j + (e'.fullG i j - e.fullG i j) := by
    subst he; exact fun _ _ => rfl
  have P2 : ∀ i j, h'.recPassUnw i j = h.recPassUnw i j + (h'.fullG i j - h.fullG i j) := by
    subst hh; exact fun _ _ => rfl
  have V1 : ∀ i j, e'.recPassWtd i j = e.recPassWtd i j + (if i ∈ e.curSt.activeSet ∨ j ∈ e.curSt.activeSet then
      ((torusSpatialWeight H.L i j : ℝ) : ℂ) * (e'.fullG i j - e.fullG i j) else 0) := by subst he; exact fun _ _ => rfl
  have V2 : ∀ i j, h'.recPassWtd i j = h.recPassWtd i j + (if i ∈ h.curSt.activeSet ∨ j ∈ h.curSt.activeSet then
      ((torusSpatialWeight H.L i j : ℝ) : ℂ) * (h'.fullG i j - h.fullG i j) else 0) := by subst hh; exact fun _ _ => rfl
  clear he hh
  have gd : ∀ i ∈ T.K_0 ∩ e0.curSt.activeSet, ∀ j ∈ T.K_0 ∩ e0.curSt.activeSet,
      ‖(e'.fullG i j - e.fullG i j) - (h'.fullG i j - h.fullG i j)‖ ≤ X ^ 416 * δ := by
    intro i hi j hj
    obtain ⟨hi1, hi2⟩ := Finset.mem_inter.mp hi
    have hiR := Q.Gn.inR i (Or.inl hi1) hi2
    have hj2 := (Finset.mem_inter.mp hj).2
    exact inc_le (n := 415) hX hδ (Q.G_near hiR hj2).2.2 (Q'.G_near hiR hj2).2.2
  constructor
  · intro i hi j hj
    rw [W1, W2]
    refine add_sub_le (hR.W i hi j hj) ?_
    simp only [Q'.rel.act_iff (QB hi), Q'.rel.act_iff (QB hj)]
    split_ifs with ha
    · have hiR := Q.inR (Or.inr (T.htest_sub_Q0 hi)) (hact ha.1)
      have hjR := Q.inR (Or.inr (T.htest_sub_Q0 hj)) (hact ha.2)
      rw [← mul_sub]
      exact wm (n := 463) (F.wtT i hi j hj) (inc_le (n := 462) hX hδ
        (Q.W_near hiR hjR (hact ha.1) (hact ha.2)).2.2 (Q'.W_near hiR hjR ha.1 ha.2).2.2) (by norm_num)
    · rwa [sub_zero, norm_zero]
  · intro i hi
    rw [U1, U2]
    refine add_sub_le (hR.U i hi) ?_
    simp only [Q'.rel.act_iff (QB hi)]
    split_ifs with ha
    · have hiR := Q.inR (Or.inr (T.htest_sub_Q0 hi)) (hact ha)
      exact up (by norm_num) (inc_le (n := 460) hX hδ (Q.U_near hiR (hact ha)).2.2 (Q'.U_near hiR ha).2.2)
    · rwa [sub_zero, norm_zero]
  · intro i hi
    rw [H1, H2]
    refine add_sub_le (E := ℝ) (hR.H4 i hi) ?_
    simp only [Q'.rel.act_iff (QB hi)]
    split_ifs with ha
    · have hiR := Q.inR (Or.inr (T.htest_sub_Q0 hi)) (hact ha)
      exact up (by norm_num) (inc_le (E := ℝ) (n := 1852) hX hδ (Q.H_near hiR (hact ha)) (Q'.H_near hiR ha))
    · rwa [sub_zero, norm_zero]
  · intro i hi
    rw [S1, S2]
    refine add_sub_le (E := ℝ) (hR.S i hi) ?_
    simp only [Q'.rel.act_iff (QB hi)]
    split_ifs with ha
    · have hi0 := Or.inr (a := i ∈ T.K_0) (T.htest_sub_Q0 hi)
      exact up (by norm_num) (inc_le (E := ℝ) (n := 1848) hX hδ (Q.S_near hi0 (hact ha)) (Q'.S_near hi0 ha))
    · rwa [sub_zero, norm_zero]
  · rw [J1, J2]
    exact add_sub_le hR.J (up (by norm_num) (J_near Q Q' V ⟨hV.kU, hV.kB⟩))
  · rw [L1, L2]
    exact add_sub_le hR.Lf (up (by norm_num) (L_near Q Q' V F.gS ⟨hV.dU, hV.dB⟩))
  · intro i hi j hj
    rw [P1, P2]
    exact add_sub_le (hR.passU i hi j hj) (up (by norm_num) (gd i hi j hj))
  · intro i hi j hj
    rw [V1, V2]
    refine add_sub_le (hR.passW i hi j hj) ?_
    have hi1 := (Finset.mem_inter.mp hi).1
    have hj1 := (Finset.mem_inter.mp hj).1
    simp only [Q.rel.act_iff (Q.Gn.KB hi1), Q.rel.act_iff (Q.Gn.KB hj1)]
    split_ifs with ha
    · rw [← mul_sub]
      exact wm (n := 416) (F.wtK i hi1 j hj1) (gd i hi j hj) (by norm_num)
    · rwa [sub_zero, norm_zero]

/-- Records of the entering states vanish. -/
structure RecZero (st : TileExecState P H T) : Prop where
  W : ∀ i j, st.recW i j = 0
  U : ∀ i, st.recU i = 0
  H4 : ∀ i, st.recH i = 0
  S : ∀ i, st.recS i = 0
  J : st.recJ = 0
  Lf : st.recL = 0
  passU : ∀ i j, st.recPassUnw i j = 0
  passW : ∀ i j, st.recPassWtd i j = 0

lemma recN_zero {K : Finset (Torus3D H.L)} (h1 : RecZero e0) (h2 : RecZero h0) : RecN T K 0 e0 h0 := by
  constructor
  · intro i _ j _; rw [h1.W, h2.W, sub_zero, norm_zero]
  · intro i _; rw [h1.U, h2.U, sub_zero, norm_zero]
  · intro i _; rw [h1.H4, h2.H4, sub_zero, abs_zero]
  · intro i _; rw [h1.S, h2.S, sub_zero, abs_zero]
  · rw [h1.J, h2.J, sub_zero, norm_zero]
  · rw [h1.Lf, h2.Lf, sub_zero, norm_zero]
  · intro i _ j _; rw [h1.passU, h2.passU, sub_zero, norm_zero]
  · intro i _ j _; rw [h1.passW, h2.passW, sub_zero, norm_zero]

lemma RecN.mono {K : Finset (Torus3D H.L)} {η η' : ℝ} (h1 : RecN T K η e h) (hη : η ≤ η') : RecN T K η' e h :=
  ⟨fun i hi j hj => (h1.W i hi j hj).trans hη, fun i hi => (h1.U i hi).trans hη, fun i hi => (h1.H4 i hi).trans hη,
    fun i hi => (h1.S i hi).trans hη, h1.J.trans hη, h1.Lf.trans hη, fun i hi j hj => (h1.passU i hi j hj).trans hη,
    fun i hi j hj => (h1.passW i hi j hj).trans hη⟩

lemma iter_act_sub (ω : TileOmega P H T) (ini : TileExecState P H T) (k : ℕ) :
    (iterFree T A ω ini (k + 1)).curSt.activeSet ⊆ (iterFree T A ω ini k).curSt.activeSet := by
  rw [iterFree_succ]
  exact stepTileExecK_active_subset T T.K_0 A ω (iterFree T A ω ini k)

lemma slots_le (Gn : EntG T X δ B R e0 h0) : (T.numSlots : ℝ) ≤ X ^ 41 := by
  refine le_trans ?_ Gn.cardK
  have h1 : T.slotList.toFinset.card = T.numSlots := List.toFinset_card_of_nodup T.hslots_nodup
  rw [← h1]
  exact_mod_cast Finset.card_le_card T.hslots_sub_K0

/-- Everything the comparison needs at entry. -/
structure Ent (T : TileConfig P H s l) (X δ : ℝ) (B R : Finset (Torus3D H.L)) (e0 h0 : TileExecState P H T) :
    Prop where
  D : EntD T X δ B e0 h0
  G : EntG T X δ B R e0 h0
  C : EntC T X B e0
  F : FixOK T X
  ze : RecZero e0
  zh : RecZero h0
  /-- Both entering inverses are symmetric. -/
  ge : e0.fullGᵀ = e0.fullG
  gh : h0.fullGᵀ = h0.fullG

/-- The divisors of one of the runs are bounded up to `k`. -/
def DivTo (T : TileConfig P H s l) (X A : ℝ) (ω : TileOmega P H T) (e0 h0 : TileExecState P H T) (k : ℕ) : Prop :=
  (∀ j ≤ k, DivOK T (X ^ 100) e0 (iterFree T A ω e0 j)) ∨ ∀ j ≤ k, DivOK T (X ^ 100) h0 (iterFree T A ω h0 j)

lemma DivTo.mono {ω : TileOmega P H T} {j k : ℕ} (hjk : j ≤ k) (h1 : DivTo T X A ω e0 h0 k) : DivTo T X A ω e0 h0 j :=
  h1.imp (fun h i hi => h i (hi.trans hjk)) fun h i hi => h i (hi.trans hjk)

/-- `Pre` at an alarm-free prefix with bounded divisors. -/
theorem pre_at (E : Ent T X δ B R e0 h0) (ω : TileOmega P H T) {k : ℕ} (hk : k ≤ T.numSlots)
    (hal : (iterFree T A ω e0 k).spatialAlarm = false) (hor : DivTo T X A ω e0 h0 k) :
    Pre T X δ B R e0 h0 (iterFree T A ω e0 k) (iterFree T A ω h0 k) :=
  ⟨E.D, E.G, E.C, rel_at E.D ω hk hal, (green_near E.D E.G ω hk hal hor).2.2⟩

/-- Ports a step may delete at a prefix. -/
def DelP (T : TileConfig P H s l) (st : TileExecState P H T) (V : Finset (PortIdx T)) : Prop :=
  ∃ Z : Finset (Torus3D H.L), (∀ z ∈ Z, (st.curSt.site z).kind ≠ .terminal ∧ z ∈ casR T) ∧
    (∀ p ∈ V, portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p) ∧ Z.card ≤ (2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3

/-- **All records of the two runs are close.** -/
theorem rec_run (E : Ent T X δ B R e0 h0) (ω : TileOmega P H T) {k : ℕ} (hk : k ≤ T.numSlots)
    (hal : (iterFree T A ω e0 k).spatialAlarm = false) (hor : DivTo T X A ω e0 h0 k)
    (hB : ∀ j < k, ∀ V, DelP T (iterFree T A ω e0 j) V → BlkOK T X (iterFree T A ω e0 j) V) :
    RecN T (T.K_0 ∩ e0.curSt.activeSet) (k * (X ^ 3800 * δ)) (iterFree T A ω e0 k) (iterFree T A ω h0 k) := by
  have hX := E.D.hX
  have hδ := E.D.hδ
  induction k with
  | zero => rw [Nat.cast_zero, zero_mul]; exact recN_zero E.ze E.zh
  | succ k ih =>
    have hal0 := alarm_mono (A := A) ω (by rw [E.D.stE, E.D.alE]) (Nat.le_succ k) hal
    have i1 := ih (by omega) hal0 (hor.mono (Nat.le_succ k)) fun j hj => hB j (by omega)
    have z0 : (0 : ℝ) ≤ X ^ 3800 * δ := mul_nonneg (by linarith [one_le_pow_X hX 3800]) hδ
    have hs : ((k + 1 : ℕ) : ℝ) * (X ^ 3800 * δ) = k * (X ^ 3800 * δ) + X ^ 3800 * δ := by push_cast; ring
    rw [hs]
    cases step_at (A := A) E.D ω hk hal with
    | quiet c rd rd' he hh =>
      rw [he, hh]
      exact ⟨i1.W, i1.U, i1.H4, i1.S, i1.J, i1.Lf, i1.passU, i1.passW⟩ |> fun r : RecN T _ _ _ _ =>
        r.mono (le_add_of_nonneg_right z0)
    | edit V f pe ph Z dE dH he hh gE gH zE zH edE edH cE cH zA vA zC =>
      exact rec_step E.F (pre_at E ω (by omega) hal0 (hor.mono (Nat.le_succ k))) (pre_at E ω hk hal hor)
        (iter_act_sub ω e0 k) he hh (hB k (Nat.lt_succ_self k) V ⟨Z, zA, vA, zC⟩) i1

/-- The common bound. -/
theorem rec_run' (E : Ent T X δ B R e0 h0) (ω : TileOmega P H T) {k : ℕ} (hk : k ≤ T.numSlots)
    (hal : (iterFree T A ω e0 k).spatialAlarm = false) (hor : DivTo T X A ω e0 h0 k)
    (hB : ∀ j < k, ∀ V, DelP T (iterFree T A ω e0 j) V → BlkOK T X (iterFree T A ω e0 j) V) :
    RecN T (T.K_0 ∩ e0.curSt.activeSet) (X ^ 1000)⁻¹ (iterFree T A ω e0 k) (iterFree T A ω h0 k) ∧
      ‖GapAL.recLN T (iterFree T A ω e0 k) - GapAL.recLN T (iterFree T A ω h0 k)‖ ≤ (X ^ 600)⁻¹ := by
  have hX := E.D.hX
  have hδ := E.D.hδ
  have h1 := rec_run E ω hk hal hor hB
  have z0 : (0 : ℝ) ≤ X ^ 3800 * δ := mul_nonneg (by linarith [one_le_pow_X hX 3800]) hδ
  have hle : (k : ℝ) * (X ^ 3800 * δ) ≤ X ^ 3841 * δ := by
    have : (k : ℝ) ≤ X ^ 41 := (Nat.cast_le.mpr hk).trans (slots_le E.G)
    calc _ ≤ X ^ 41 * (X ^ 3800 * δ) := mul_le_mul_of_nonneg_right this z0
      _ = X ^ 3841 * δ := by rw [← mul_assoc, ← pow_add]
  refine ⟨h1.mono (hle.trans (small_of hX hδ E.D.hs (by norm_num))), ?_⟩
  obtain ⟨s1, s2⟩ := symS_run (A := A) E.D ⟨E.ge, by rw [E.ze.Lf]; exact LapS.zero⟩
    ⟨E.gh, by rw [E.zh.Lf]; exact LapS.zero⟩ ω hk hal
  have hnS : 2 + 32 * ((T.Q_0.card + T.Q_0.card : ℕ) : ℝ) ≤ X ^ 400 := by
    have h2 := E.G.cardQ
    have h3 := one_le_pow_X hX 41
    have h4 : X ^ 7 * X ^ 41 ≤ X ^ 400 := by rw [← pow_add]; exact pow_le_pow_X hX (by norm_num)
    have h5 : (2 : ℝ) ^ 7 ≤ X ^ 7 := pow_le_pow_left₀ (by norm_num) hX 7
    push_cast
    nlinarith
  refine (recLN_sub_le s1 s2).trans ((mul_le_mul_of_nonneg_right hnS (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_left (h1.Lf.trans hle) (by linarith [one_le_pow_X hX 400])).trans ?_))
  rw [← mul_assoc, ← pow_add]
  exact small_of hX hδ E.D.hs (by norm_num)

end

end Anderson3D.GapTrans
