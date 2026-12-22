import Anderson3D.GapTransRec

/-!
# Transfer stored → exact, 13: both directions for the runs without numerical stops

`accept_free`: if the stored run passes the middle test, the exact run obeys the outer bounds.
`reject_free`: if the exact run has no alarm and stays below the inner thresholds, the stored run passes
the middle test.  The divisor in the second direction is `(1 + G₀ V)⁻¹ = 1 - G_k V` on the edited set.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open AndersonTools

noncomputable section

section Div
variable {L : ℕ} [NeZero L]

/-- **`(1 + G_SS V)⁻¹ = 1 - W_SS V`** with `W` the updated inverse. -/
theorem dvs_inv (G : Matrix (Torus3D L) (Torus3D L) ℂ) (S : Finset (Torus3D L)) (V : Torus3D L → ℂ)
    (hu : IsUnit (dvs G S V).det) : (dvs G S V)⁻¹ =
      1 - ((woodburyUpdateRes G S V).submatrix Subtype.val Subtype.val) * Matrix.diagonal fun z => V z.1 := by
  have e0 : ((woodburyUpdateRes G S V).submatrix (Subtype.val : {z // z ∈ S} → _) Subtype.val) =
      (incl S)ᵀ * (woodburyUpdateRes G S V * incl S) := by
    ext a b; rw [inclT_mul, mul_incl]; rfl
  have h1 := Matrix.mul_nonsing_inv _ hu
  have h2 := Matrix.nonsing_inv_mul _ hu
  rw [e0, wood_eq]
  rw [dvs_eq] at h1 h2 ⊢
  set D := Matrix.diagonal fun z : {z // z ∈ S} => V z.1
  set g := (incl S)ᵀ * (G * incl S) with hg
  set M := (1 + g * D)⁻¹
  have e1 : (incl S)ᵀ * ((G - G * incl S * (D * M) * ((incl S)ᵀ * G)) * incl S) = g - g * (D * M) * g := by
    rw [hg]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [e1]
  have h3 : g * D * M = 1 - M := by rw [← h1, Matrix.add_mul, Matrix.one_mul]; abel
  have h4 : M * (g * D) = 1 - M := by rw [← h2, Matrix.mul_add, Matrix.mul_one]; abel
  have h5 : g * (D * M) * g * D = g * D - (1 - M) := by
    calc g * (D * M) * g * D = g * D * M * (g * D) := by simp only [Matrix.mul_assoc]
      _ = g * D - (1 - M) := by rw [h3, Matrix.sub_mul, Matrix.one_mul, h4]
  rw [Matrix.sub_mul, h5]; abel

end Div

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {X δ A : ℝ}
  {B R : Finset (Torus3D H.L)} {e0 h0 e h : TileExecState P H T}

/-- Numerical room between the three levels of thresholds. -/
structure GapC (T : TileConfig P H s l) (X A : ℝ) : Prop where
  hXt : X = T.t⁻¹
  A1 : 1 ≤ A
  AX : A ≤ X
  gs : (X ^ 600)⁻¹ ≤ 1 / 20 * T.t ^ Freedman.sPar
  gh : (X ^ 600)⁻¹ ≤ 1 / 20 * T.Hscale * T.t ^ (Freedman.kPar / 4)
  gd : (X ^ 600)⁻¹ ≤ 1 / 20 * T.t ^ (T.rExp - P.d_col)
  gdd : T.t ^ (T.rExp - P.d_col / 2) ≤ 2 / 5 * T.t ^ (T.rExp - P.d_col)
  ga : (X ^ 600)⁻¹ ≤ 1 / 20 * T.t ^ (Freedman.aStarPar / 2)

/-- Inner bounds of one state (complement of the failure event). -/
structure InBound (T : TileConfig P H s l) (A : ℝ) (K : Finset (Torus3D H.L)) (st : TileExecState P H T) : Prop where
  W : ∀ i ∈ T.Q_test, ∀ j ∈ T.Q_test, ‖st.recW i j‖ ≤ 1 / 4 * T.t ^ Freedman.sPar
  U : ∀ i ∈ T.Q_test, ‖st.recU i‖ ≤ 1 / 4 * T.t ^ Freedman.sPar
  H4 : ∀ i ∈ T.Q_test, |st.recH i| ≤ 1 / 4 * T.Hscale * T.t ^ (Freedman.kPar / 4)
  S : ∀ i ∈ T.Q_test, st.recS i ≤ T.t ^ (T.rExp - P.d_col / 2)
  J : ‖st.recJ‖ ≤ 1 / 4 * T.t ^ (Freedman.aStarPar / 2)
  Lf : ‖st.recL‖ ≤ 1 / 4 * T.t ^ (Freedman.aStarPar / 2)
  passU : ∀ i ∈ K, ∀ j ∈ K, ‖st.recPassUnw i j‖ ≤ 3 / 8 * A
  passW : ∀ i ∈ K, ∀ j ∈ K, ‖st.recPassWtd i j‖ ≤ 3 / 8 * A
  lap : ‖GapAL.recLN T st‖ ≤ 1 / 20 * T.t ^ (Freedman.aStarPar / 2)

lemma GapC.pow (g : GapC T X A) : T.t ^ (-100 : ℝ) = X ^ 100 := by
  rw [Real.rpow_neg T.t_pos.le, g.hXt, inv_pow]
  congr 1
  exact_mod_cast Real.rpow_natCast T.t 100

lemma GapC.scale (_g : GapC T X A) : 0 < T.t ^ Freedman.sPar ∧ 0 < T.Hscale * T.t ^ (Freedman.kPar / 4) ∧
    0 < T.t ^ (T.rExp - P.d_col) ∧ 0 < T.t ^ (Freedman.aStarPar / 2) :=
  ⟨Real.rpow_pos_of_pos T.t_pos _, mul_pos (Real.rpow_pos_of_pos T.t_pos _) (Real.rpow_pos_of_pos T.t_pos _),
    Real.rpow_pos_of_pos T.t_pos _, Real.rpow_pos_of_pos T.t_pos _⟩

lemma near_norm {E : Type*} [SeminormedAddCommGroup E] {a b : E} {η c c' : ℝ} (h1 : ‖a - b‖ ≤ η) (h2 : ‖b‖ ≤ c)
    (h3 : c + η ≤ c') : ‖a‖ ≤ c' := by
  have := norm_add_le (a - b) b
  rw [sub_add_cancel] at this
  linarith

lemma eta_le (hX : 2 ≤ X) : (X ^ 1000)⁻¹ ≤ (X ^ 600)⁻¹ :=
  inv_anti₀ (by linarith [one_le_pow_X hX 600]) (pow_le_pow_X hX (by norm_num))

lemma eta_le_A (g : GapC T X A) (hX : 2 ≤ X) : (X ^ 1000)⁻¹ ≤ 1 / 8 * A := by
  have h1 : (X ^ 1000)⁻¹ ≤ (X ^ 3)⁻¹ := inv_anti₀ (by linarith [one_le_pow_X hX 3]) (pow_le_pow_X hX (by norm_num))
  have h2 : (X ^ 3)⁻¹ ≤ 1 / 8 := by
    rw [one_div]; refine inv_anti₀ (by norm_num) ?_
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  linarith [g.A1]

/-- Middle bounds of the stored state and closeness give outer bounds of the exact state. -/
lemma outer_of_mid (g : GapC T X A) (hX : 2 ≤ X) {K : Finset (Torus3D H.L)} (hR : RecN T K (X ^ 1000)⁻¹ e h)
    (hm : RecBound T A (1 / H.κ.val) (1 / (2 * H.κ.val)) (1 / (2 * H.κ.val)) K h) :
    RecBound T A 2 (3 / 5) 1 K e := by
  have q := eta_le hX
  have k1 : 1 ≤ 1 / H.κ.val := by rw [le_div_iff₀ H.κ.pos]; linarith [H.κ.hi]
  have k2 : 1 / H.κ.val ≤ 16 / 15 := by rw [div_le_iff₀ H.κ.pos]; linarith [H.κ.lo]
  have k3 : 1 / (2 * H.κ.val) = 1 / H.κ.val / 2 := by have := H.κ.pos; field_simp
  rw [k3] at hm
  clear k3
  generalize 1 / H.κ.val = f at *
  have qA := eta_le_A g hX
  obtain ⟨p1, p2, p3, p4⟩ := g.scale
  have a1 := mul_le_mul_of_nonneg_right k1 p1.le; have b1 := mul_le_mul_of_nonneg_right k2 p1.le
  have a2 := mul_le_mul_of_nonneg_right k1 p2.le; have b2 := mul_le_mul_of_nonneg_right k2 p2.le
  have a3 := mul_le_mul_of_nonneg_right k1 p3.le; have b3 := mul_le_mul_of_nonneg_right k2 p3.le
  have a4 := mul_le_mul_of_nonneg_right k1 p4.le; have b4 := mul_le_mul_of_nonneg_right k2 p4.le
  have a5 := mul_le_mul_of_nonneg_right k1 (zero_le_one.trans g.A1)
  have b5 := mul_le_mul_of_nonneg_right k2 (zero_le_one.trans g.A1)
  have hA := g.A1
  constructor
  · exact fun i hi j hj => near_norm (hR.W i hi j hj) (hm.W i hi j hj) (by linarith [g.gs])
  · exact fun i hi => near_norm (hR.U i hi) (hm.U i hi) (by linarith [g.gs])
  · exact fun i hi => near_norm (E := ℝ) (hR.H4 i hi) (hm.H4 i hi) (by linarith [g.gh])
  · intro i hi; linarith [(abs_le.mp (hR.S i hi)).2, hm.S i hi, g.gd]
  · exact near_norm hR.J hm.J (by linarith [g.ga])
  · exact near_norm hR.Lf hm.Lf (by linarith [g.ga])
  · exact fun i hi j hj => near_norm (hR.passU i hi j hj) (hm.passU i hi j hj) (by linarith)
  · exact fun i hi j hj => near_norm (hR.passW i hi j hj) (hm.passW i hi j hj) (by linarith)

lemma outer_of_in (g : GapC T X A) {K : Finset (Torus3D H.L)} (hm : InBound T A K e) : RecBound T A 2 (3 / 5) 1 K e := by
  obtain ⟨p1, p2, p3, p4⟩ := g.scale
  have hA := g.A1
  exact ⟨fun i hi j hj => (hm.W i hi j hj).trans (by linarith), fun i hi => (hm.U i hi).trans (by linarith),
    fun i hi => (hm.H4 i hi).trans (by linarith), fun i hi => (hm.S i hi).trans (by linarith [g.gdd]),
    hm.J.trans (by linarith), hm.Lf.trans (by linarith), fun i hi j hj => (hm.passU i hi j hj).trans (by linarith),
    fun i hi j hj => (hm.passW i hi j hj).trans (by linarith)⟩

lemma RecN.symm {K : Finset (Torus3D H.L)} {η : ℝ} (hR : RecN T K η e h) : RecN T K η h e := by
  constructor
  · intro i hi j hj; rw [norm_sub_rev]; exact hR.W i hi j hj
  · intro i hi; rw [norm_sub_rev]; exact hR.U i hi
  · intro i hi; rw [abs_sub_comm]; exact hR.H4 i hi
  · intro i hi; rw [abs_sub_comm]; exact hR.S i hi
  · rw [norm_sub_rev]; exact hR.J
  · rw [norm_sub_rev]; exact hR.Lf
  · intro i hi j hj; rw [norm_sub_rev]; exact hR.passU i hi j hj
  · intro i hi j hj; rw [norm_sub_rev]; exact hR.passW i hi j hj

lemma mid_of_in (g : GapC T X A) (hX : 2 ≤ X) {K : Finset (Torus3D H.L)} (hR : RecN T K (X ^ 1000)⁻¹ e h)
    (hm : InBound T A K e) : RecBound T A (1 / H.κ.val) (1 / (2 * H.κ.val)) (1 / (2 * H.κ.val)) K h := by
  have q := eta_le hX
  have k1 : 1 ≤ 1 / H.κ.val := by rw [le_div_iff₀ H.κ.pos]; linarith [H.κ.hi]
  have k2 : 1 / H.κ.val ≤ 16 / 15 := by rw [div_le_iff₀ H.κ.pos]; linarith [H.κ.lo]
  have k3 : 1 / (2 * H.κ.val) = 1 / H.κ.val / 2 := by have := H.κ.pos; field_simp
  rw [k3]
  clear k3
  generalize 1 / H.κ.val = f at *
  have qA := eta_le_A g hX
  obtain ⟨p1, p2, p3, p4⟩ := g.scale
  have a1 := mul_le_mul_of_nonneg_right k1 p1.le; have b1 := mul_le_mul_of_nonneg_right k2 p1.le
  have a2 := mul_le_mul_of_nonneg_right k1 p2.le; have b2 := mul_le_mul_of_nonneg_right k2 p2.le
  have a3 := mul_le_mul_of_nonneg_right k1 p3.le; have b3 := mul_le_mul_of_nonneg_right k2 p3.le
  have a4 := mul_le_mul_of_nonneg_right k1 p4.le; have b4 := mul_le_mul_of_nonneg_right k2 p4.le
  have a5 := mul_le_mul_of_nonneg_right k1 (zero_le_one.trans g.A1)
  have b5 := mul_le_mul_of_nonneg_right k2 (zero_le_one.trans g.A1)
  have hA := g.A1
  replace hR := hR.symm
  constructor
  · exact fun i hi j hj => near_norm (hR.W i hi j hj) (hm.W i hi j hj) (by linarith [g.gs])
  · exact fun i hi => near_norm (hR.U i hi) (hm.U i hi) (by linarith [g.gs])
  · exact fun i hi => near_norm (E := ℝ) (hR.H4 i hi) (hm.H4 i hi) (by linarith [g.gh])
  · intro i hi; linarith [(abs_le.mp (hR.S i hi)).2, hm.S i hi, g.gd, g.gdd]
  · exact near_norm hR.J hm.J (by linarith [g.ga])
  · exact near_norm hR.Lf hm.Lf (by linarith [g.ga])
  · exact fun i hi j hj => near_norm (hR.passU i hi j hj) (hm.passU i hi j hj) (by linarith)
  · exact fun i hi j hj => near_norm (hR.passW i hi j hj) (hm.passW i hi j hj) (by linarith)

/-- The passive sets of the two entering states agree. -/
lemma pass_eq (E : Ent T X δ B R e0 h0) : T.K_0 ∩ h0.curSt.activeSet = T.K_0 ∩ e0.curSt.activeSet := by
  ext i
  simp only [Finset.mem_inter]
  exact and_congr_right fun hi => E.D.rel.act_iff (E.G.KB hi)

/-- **Input on the deleted blocks of the exact run**: they are invertible, with inverses at most `2` and
`X^20`, at every alarm-free prefix up to which the outer record bounds and the divisor bounds hold. -/
def BlkHyp (T : TileConfig P H s l) (X A : ℝ) (e0 : TileExecState P H T) (ω : TileOmega P H T) : Prop :=
  ∀ k < T.numSlots, (iterFree T A ω e0 k).spatialAlarm = false →
    (∀ j ≤ k, RecBound T A 2 (3 / 5) 1 (T.K_0 ∩ e0.curSt.activeSet) (iterFree T A ω e0 j)) →
    (∀ j ≤ k, DivOK T (2 * X ^ 100) e0 (iterFree T A ω e0 j)) →
    ∀ V, DelP T (iterFree T A ω e0 k) V → BlkOK T X (iterFree T A ω e0 k) V

lemma al_le (E : Ent T X δ B R e0 h0) {ω : TileOmega P H T} (hal : (iterFree T A ω e0 T.numSlots).spatialAlarm = false)
    {k : ℕ} (hk : k ≤ T.numSlots) : (iterFree T A ω e0 k).spatialAlarm = false :=
  alarm_mono ω (by rw [E.D.stE, E.D.alE]) hk hal

/-- **(4), accept direction.** -/
theorem accept_free (E : Ent T X δ B R e0 h0) (g : GapC T X A) (ω : TileOmega P H T) (hB : BlkHyp T X A e0 ω)
    (hm : MidBound T A fun n => iterFree T A ω h0 n) : OuterBound T A fun n => iterFree T A ω e0 n := by
  have hX := E.D.hX
  have hal : (iterFree T A ω e0 T.numSlots).spatialAlarm = false :=
    ((relD_run (A := A) E.D ω T.numSlots le_rfl).1).symm.trans hm.no_alarm
  have hdiv : ∀ k ≤ T.numSlots, DivTo T X A ω e0 h0 k := fun k hk => Or.inr fun j hj =>
    ⟨hm.div_unit j (hj.trans hk), by
      have := hm.div_le j (hj.trans hk)
      rw [g.pow] at this
      exact Traces.opNormLe_mono this (H.κ.mul_le (by have := E.D.hX; positivity))⟩
  have hD : ∀ k ≤ T.numSlots, DivOK T (2 * X ^ 100) e0 (iterFree T A ω e0 k) := fun k hk =>
    (green_near E.D E.G ω hk (al_le E hal hk) (hdiv k hk)).1
  have hmr : ∀ k ≤ T.numSlots, RecBound T A (1 / H.κ.val) (1 / (2 * H.κ.val)) (1 / (2 * H.κ.val)) (T.K_0 ∩ e0.curSt.activeSet) (iterFree T A ω h0 k) :=
    fun k hk => by have := hm.records k hk; rwa [← pass_eq E]
  have key : ∀ k ≤ T.numSlots, (∀ j < k, ∀ V, DelP T (iterFree T A ω e0 j) V → BlkOK T X (iterFree T A ω e0 j) V) ∧
      ∀ j ≤ k, RecBound T A 2 (3 / 5) 1 (T.K_0 ∩ e0.curSt.activeSet) (iterFree T A ω e0 j) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hb : ∀ j < 0, ∀ V, DelP T (iterFree T A ω e0 j) V → BlkOK T X (iterFree T A ω e0 j) V :=
        fun j hj => absurd hj (Nat.not_lt_zero j)
      refine ⟨hb, fun j hj => ?_⟩
      rw [Nat.le_zero.mp hj]
      exact outer_of_mid g hX (rec_run' E ω hk (al_le E hal hk) (hdiv 0 hk) hb).1 (hmr 0 hk)
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hb : ∀ j < k + 1, ∀ V, DelP T (iterFree T A ω e0 j) V → BlkOK T X (iterFree T A ω e0 j) V := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | h'
        · exact i1 j h'
        · subst h'
          exact hB j (by omega) (al_le E hal (by omega)) i2 fun i hi => hD i (by omega)
      refine ⟨hb, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j (k + 1) with h' | h'
      · exact i2 j (by omega)
      · obtain rfl : j = k + 1 := by omega
        exact outer_of_mid g hX (rec_run' E ω hk (al_le E hal hk) (hdiv _ hk) hb).1 (hmr _ hk)
  obtain ⟨k1, k2⟩ := key T.numSlots le_rfl
  refine ⟨hal, k2, fun k hk => (hD k hk).1, fun k hk => ?_, fun k hk => ?_⟩
  · have := (hD k hk).2
    rwa [← g.pow] at this
  · have h1 := (rec_run' E ω hk (al_le E hal hk) (hdiv k hk) fun j hj => k1 j (by omega)).2
    obtain ⟨_, _, _, p4⟩ := g.scale
    have k2 : 1 / H.κ.val ≤ 16 / 15 := by rw [div_le_iff₀ H.κ.pos]; linarith [H.κ.lo]
    have b4 := mul_le_mul_of_nonneg_right k2 p4.le
    exact near_norm h1 (hm.lapN k hk) (by linarith [g.ga])

/-- The passive record is the change of the inverse. -/
lemma pass_tel (E : Ent T X δ B R e0 h0) (ω : TileOmega P H T) {k : ℕ} (hk : k ≤ T.numSlots)
    (hal : (iterFree T A ω e0 k).spatialAlarm = false) (i j : Torus3D H.L) :
    (iterFree T A ω e0 k).fullG i j = e0.fullG i j + (iterFree T A ω e0 k).recPassUnw i j := by
  induction k with
  | zero =>
    have : (iterFree T A ω e0 0).recPassUnw i j = 0 := E.ze.passU i j
    rw [this, add_zero]; rfl
  | succ k ih =>
    have i1 := ih (by omega) (alarm_mono (A := A) ω (by rw [E.D.stE, E.D.alE]) (Nat.le_succ k) hal)
    cases step_at (A := A) E.D ω hk hal with
    | quiet c rd rd' he hh => rw [he]; exact i1
    | edit V f pe ph Z dE dH he hh gE gH zE zH edE edH cE cH zA vA zC =>
      have h1 : (iterFree T A ω e0 (k + 1)).recPassUnw i j = (iterFree T A ω e0 k).recPassUnw i j +
          ((iterFree T A ω e0 (k + 1)).fullG i j - (iterFree T A ω e0 k).fullG i j) := by rw [he]; rfl
      rw [h1, i1]; ring

/-- The operator at a prefix is the entering one times `1 + G₀ V`. -/
lemma op_fac (E : Ent T X δ B R e0 h0) (R' : RelD T X δ B e0 h0 e h) :
    tilePhysOp T e = tilePhysOp T e0 * (1 + e0.fullG * Matrix.diagonal e.cumDiagShift) := by
  rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, E.G.opE, Matrix.one_mul]
  unfold tilePhysOp
  have h1 : Matrix.diagonal (tilePhysDiag T e) = Matrix.diagonal (tilePhysDiag T e0) + Matrix.diagonal e.cumDiagShift := by
    rw [Matrix.diagonal_add]; congr 1; funext i; exact R'.diag i
  rw [h1, R'.eE]; abel

/-- Invertible operator gives invertible divisor. -/
lemma div_unit_of_op (E : Ent T X δ B R e0 h0) (R' : RelD T X δ B e0 h0 e h) (hu : IsUnit (tilePhysOp T e).det) :
    IsUnit (cumDivisor T e0 e).det := by
  rw [op_fac E R', Matrix.det_mul] at hu
  exact (dvs_unit_iff e0.fullG e.editedSet e.cumDiagShift fun z hz => (R'.cumS z hz).1).2 (isUnit_of_mul_isUnit_right hu)

lemma pow99_le (kf : Factor) (hX : 2 ≤ X) : X ^ 99 ≤ kf.val * X ^ 100 := by
  have h : 0 < X ^ 99 := by positivity
  have h1 : X ^ 100 = X * X ^ 99 := pow_succ' X 99
  have h2 : 1 ≤ kf.val * X := by nlinarith [kf.lo]
  calc X ^ 99 = 1 * X ^ 99 := (one_mul _).symm
    _ ≤ kf.val * X * X ^ 99 := mul_le_mul_of_nonneg_right h2 h.le
    _ = _ := by rw [h1, mul_assoc]

/-- A small divisor inverse of the exact run gives one below `X^100` for the stored run. -/
lemma div_h (E : Ent T X δ B R e0 h0) (R' : RelD T X δ B e0 h0 e h) (hu : IsUnit (cumDivisor T e0 e).det)
    (hK : Traces.OpNormLe (cumDivisor T e0 e)⁻¹ (X ^ 72)) : DivOK T (X ^ 99) h0 h := by
  have hX := E.D.hX
  have hδ := E.D.hδ
  have hSA : e.editedSet ⊆ e0.curSt.activeSet := fun i hi => R'.edAct hi
  have hSR : e.editedSet ⊆ R := fun i hi => E.G.inR i (Or.inl (casR_K0 (R'.edS i hi).2.2)) (hSA hi)
  have hs : 2 * (X ^ 72 * (X ^ 41 * (X ^ (2 + 26 + 1) * δ))) ≤ 1 := by
    have h1 := small_of hX hδ E.D.hs (n := 142) (m := 2) (by norm_num)
    have h2 := half_ge_inv hX
    have h3 : X ^ 72 * (X ^ 41 * (X ^ (2 + 26 + 1) * δ)) = X ^ 142 * δ := by ring
    rw [h3]; linarith
  have hb : 2 * X ^ 72 ≤ X ^ 99 := (two_mul_pow_le hX 72).trans (pow_le_pow_X hX (by norm_num))
  have key : ∀ S', S' = e.editedSet → IsUnit (dvs h0.fullG S' h.cumDiagShift).det ∧
      Traces.OpNormLe (dvs h0.fullG S' h.cumDiagShift)⁻¹ (X ^ 99) := by
    intro S' hS'
    subst hS'
    obtain ⟨a1, a2, _⟩ := wood_near hX hδ hSR hSA (R'.edCard E.G) E.G.row (fun a _ => R'.cumN a) hu hK hs
    exact ⟨a1, Traces.opNormLe_mono a2 hb⟩
  exact key _ R'.ed

/-- **(5), reject direction.** -/
theorem reject_free (E : Ent T X δ B R e0 h0) (g : GapC T X A) (ω : TileOmega P H T) (hB : BlkHyp T X A e0 ω)
    (hal : (iterFree T A ω e0 T.numSlots).spatialAlarm = false)
    (hin : ∀ k ≤ T.numSlots, InBound T A (T.K_0 ∩ e0.curSt.activeSet) (iterFree T A ω e0 k))
    (hinv : ∀ k ≤ T.numSlots, IsUnit (tilePhysOp T (iterFree T A ω e0 k)).det) :
    MidBound T A fun n => iterFree T A ω h0 n := by
  have hX := E.D.hX
  have hX0 : 0 < X := by linarith
  have hu : ∀ k ≤ T.numSlots, IsUnit (cumDivisor T e0 (iterFree T A ω e0 k)).det := fun k hk =>
    div_unit_of_op E (rel_at E.D ω hk (al_le E hal hk)) (hinv k hk)
  -- the running inverse of the exact run alone
  have hfull : ∀ k ≤ T.numSlots, (iterFree T A ω e0 k).fullG = woodburyUpdateRes e0.fullG (iterFree T A ω e0 k).editedSet
      (iterFree T A ω e0 k).cumDiagShift := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1 : (iterFree T A ω e0 0).editedSet = ∅ := E.D.edE
      rw [h1, wood_empty]; rfl
    | succ k ih =>
      intro hk
      have i1 := ih (by omega)
      have R0 := rel_at (A := A) E.D ω (by omega : k ≤ T.numSlots) (al_le E hal (by omega))
      have u0 := hu k (by omega)
      have u1 := hu (k + 1) hk
      cases step_at (A := A) E.D ω hk (al_le E hal hk) with
      | quiet c rd rd' he hh => rw [he]; exact i1
      | edit V f pe ph Z dE dH he hh gE gH zE zH edE edH cE cH zA vA zC =>
        have s1 : (iterFree T A ω e0 (k + 1)).editedSet = (iterFree T A ω e0 k).editedSet ∪ Z := by rw [he]; exact edE
        have c1 : (iterFree T A ω e0 (k + 1)).cumDiagShift = fun i => (iterFree T A ω e0 k).cumDiagShift i + dE i := by
          rw [he]; exact cE
        have g1 : (iterFree T A ω e0 (k + 1)).fullG = woodburyUpdateRes (iterFree T A ω e0 k).fullG Z dE := by
          rw [he]; exact gE
        have v1 : IsUnit (dvs e0.fullG (iterFree T A ω e0 (k + 1)).editedSet
          (iterFree T A ω e0 (k + 1)).cumDiagShift).det := u1
        rw [s1, c1] at v1
        rw [g1, i1, s1, c1]
        exact wood_comp _ _ _ _ _ (fun z hz => (R0.cumS z hz).1) zE u0 v1
  -- its size on the edited set
  have hD72 : ∀ k ≤ T.numSlots, DivOK T (X ^ 72) e0 (iterFree T A ω e0 k) := by
    intro k hk
    have R' := rel_at (A := A) E.D ω hk (al_le E hal hk)
    refine ⟨hu k hk, ?_⟩
    have h1 : (cumDivisor T e0 (iterFree T A ω e0 k))⁻¹ = 1 - ((iterFree T A ω e0 k).fullG.submatrix Subtype.val Subtype.val) *
        Matrix.diagonal fun z : {z // z ∈ (iterFree T A ω e0 k).editedSet} => (iterFree T A ω e0 k).cumDiagShift z.1 := by
      have := dvs_inv e0.fullG (iterFree T A ω e0 k).editedSet (iterFree T A ω e0 k).cumDiagShift (hu k hk)
      rw [← hfull k hk] at this
      exact this
    rw [h1]
    have hc : (Fintype.card {z // z ∈ (iterFree T A ω e0 k).editedSet} : ℝ) ≤ X ^ 41 := by
      rw [Fintype.card_coe]; exact R'.edCard E.G
    refine Traces.opNormLe_mono (opNormLe_of_entryN (η := X ^ 31) (by positivity) hc fun a b => ?_)
      (le_of_eq (pow_add X 41 31).symm)
    have mem : ∀ a : {z // z ∈ (iterFree T A ω e0 k).editedSet}, a.1 ∈ T.K_0 ∩ e0.curSt.activeSet := fun a =>
      Finset.mem_inter.mpr ⟨casR_K0 (R'.edS a.1 a.2).2.2, R'.edAct a.2⟩
    have hG : ‖(iterFree T A ω e0 k).fullG a.1 b.1‖ ≤ X ^ 3 := by
      rw [pass_tel E ω hk (al_le E hal hk)]
      have g1 := E.G.entE a.1 (Finset.mem_inter.mp (mem a)).2 b.1 (Finset.mem_inter.mp (mem b)).2
      have g2 := (hin k hk).passU a.1 (mem a) b.1 (mem b)
      have g3 : X ≤ X ^ 2 := by nlinarith
      have g4 : 2 * X ^ 2 ≤ X ^ 3 := two_mul_pow_le hX 2
      refine (norm_add_le _ _).trans ?_
      linarith [g.AX, g.A1]
    have hGV : ‖(iterFree T A ω e0 k).fullG a.1 b.1 * (iterFree T A ω e0 k).cumDiagShift b.1‖ ≤ X ^ 29 := by
      rw [norm_mul]
      calc _ ≤ X ^ 3 * X ^ 26 := mul_le_mul hG (R'.cumN b.1).1 (norm_nonneg _) (by positivity)
        _ = X ^ 29 := by rw [← pow_add]
    rw [Matrix.sub_apply, Matrix.mul_diagonal]
    refine (norm_sub_le _ _).trans ?_
    have h1' : ‖(1 : Matrix {z // z ∈ (iterFree T A ω e0 k).editedSet} {z // z ∈ (iterFree T A ω e0 k).editedSet} ℂ) a b‖ ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    have h2 : ‖(iterFree T A ω e0 k).fullG.submatrix Subtype.val Subtype.val a b * (iterFree T A ω e0 k).cumDiagShift b.1‖ ≤ X ^ 29 := hGV
    have h3 : 2 * X ^ 29 ≤ X ^ 30 := two_mul_pow_le hX 29
    have h4 : X ^ 30 ≤ X ^ 31 := pow_le_pow_X hX (by norm_num)
    linarith [one_le_pow_X hX 29]
  have hD : ∀ k ≤ T.numSlots, DivOK T (X ^ 100) e0 (iterFree T A ω e0 k) := fun k hk =>
    ⟨(hD72 k hk).1, Traces.opNormLe_mono (hD72 k hk).2 (pow_le_pow_X hX (by norm_num))⟩
  have hdiv : ∀ k ≤ T.numSlots, DivTo T X A ω e0 h0 k := fun k hk => Or.inl fun j hj => hD j (hj.trans hk)
  have h2 : X ^ 100 ≤ 2 * X ^ 100 := by linarith [one_le_pow_X hX 100]
  have hb : ∀ j < T.numSlots, ∀ V, DelP T (iterFree T A ω e0 j) V → BlkOK T X (iterFree T A ω e0 j) V := fun j hj =>
    hB j hj (al_le E hal hj.le) (fun i hi => outer_of_in g (hin i (by omega)))
      fun i hi => ⟨(hD i (by omega)).1, Traces.opNormLe_mono (hD i (by omega)).2 h2⟩
  have hh : ∀ k ≤ T.numSlots, DivOK T (X ^ 99) h0 (iterFree T A ω h0 k) := fun k hk =>
    div_h E (rel_at E.D ω hk (al_le E hal hk)) (hD72 k hk).1 (hD72 k hk).2
  refine ⟨((relD_run (A := A) E.D ω T.numSlots le_rfl).1).trans hal, fun k hk => ?_, fun k hk => (hh k hk).1,
    fun k hk => ?_, fun k hk => ?_⟩
  · have := mid_of_in g hX (rec_run' E ω hk (al_le E hal hk) (hdiv k hk) fun j hj => hb j (by omega)).1 (hin k hk)
    rwa [← pass_eq E] at this
  · rw [g.pow]; exact Traces.opNormLe_mono (hh k hk).2 (pow99_le H.κ hX)
  · have h1 := (rec_run' E ω hk (al_le E hal hk) (hdiv k hk) fun j hj => hb j (by omega)).2
    obtain ⟨_, _, _, p4⟩ := g.scale
    rw [norm_sub_rev] at h1
    have k1 : 1 ≤ 1 / H.κ.val := by rw [le_div_iff₀ H.κ.pos]; linarith [H.κ.hi]
    have a4 := mul_le_mul_of_nonneg_right k1 p4.le
    exact near_norm h1 (hin k hk).lap (by linarith [g.ga])

end

end Anderson3D.GapTrans
