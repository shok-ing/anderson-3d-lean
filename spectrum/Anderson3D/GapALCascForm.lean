import Anderson3D.GapALCascStep

/-!
# Part A, channel `L`: operator norm of one cascade increment

`casc_form_le`: the form of `cascWeight` is at most `cStepC t^s` times the energy, at one prestate.
`casc_out_step`: the resulting bound for every outcome `CascOut` of a reversal. No Ward or Gram
bound is used, only the entry and row bounds, the marked rows and the broad comparison.
-/

namespace Anderson3D.GapALCasc

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapAL
open AndersonTools

noncomputable section

/-- Square of a double sum over a cluster with larger coefficients on the marked pairs. -/
lemma dbl_sum_sq_le {κ : Type*} [DecidableEq κ] (Z mk : Finset κ) (C : {z // z ∈ Z} → {z // z ∈ Z} → ℂ)
    {K1 K2 m n : ℝ} (hK2 : 0 ≤ K2)
    (h1 : ∀ z z', ‖C z z'‖ ≤ K1) (h2 : ∀ z z' : {z // z ∈ Z}, (z.1 ∉ mk ∨ z'.1 ∉ mk) → ‖C z z'‖ ≤ K2)
    (hm : ((Z.filter (· ∈ mk)).card : ℝ) ≤ m) (hn : (Z.card : ℝ) ≤ n) (φ ψ : κ → ℂ) :
    ‖∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C z z' * φ z.1 * ψ z'.1‖ ^ 2 ≤
      2 * (K1 * m) ^ 2 * ((∑ z ∈ Z.filter (· ∈ mk), ‖φ z‖ ^ 2) * ∑ z ∈ Z.filter (· ∈ mk), ‖ψ z‖ ^ 2) +
      2 * (K2 * n) ^ 2 * ((∑ z ∈ Z, ‖φ z‖ ^ 2) * ∑ z ∈ Z, ‖ψ z‖ ^ 2) := by
  have hcs : ∀ (M : Finset κ) (χ : κ → ℂ) {c : ℝ}, (M.card : ℝ) ≤ c →
      (∑ z ∈ M, ‖χ z‖) ^ 2 ≤ c * ∑ z ∈ M, ‖χ z‖ ^ 2 := fun M χ c hc => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq M (fun _ => (1 : ℝ)) fun z => ‖χ z‖
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  set a := ∑ z ∈ Z.filter (· ∈ mk), ‖φ z‖
  set a' := ∑ z ∈ Z.filter (· ∈ mk), ‖ψ z‖
  set b := ∑ z ∈ Z, ‖φ z‖
  set b' := ∑ z ∈ Z, ‖ψ z‖
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb0' : 0 ≤ b' := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have ha0' : 0 ≤ a' := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsub : ∀ χ : κ → ℝ, ∑ z : {z // z ∈ Z}, χ z.1 = ∑ z ∈ Z, χ z := fun χ => Finset.sum_coe_sort Z χ
  have hnorm : ‖∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C z z' * φ z.1 * ψ z'.1‖ ≤
      K1 * (a * a') + K2 * (b * b') := by
    have hpt : ∀ z z' : {z // z ∈ Z}, ‖C z z' * φ z.1 * ψ z'.1‖ ≤
        K1 * ((if z.1 ∈ mk then ‖φ z.1‖ else 0) * (if z'.1 ∈ mk then ‖ψ z'.1‖ else 0)) +
          K2 * (‖φ z.1‖ * ‖ψ z'.1‖) := fun z z' => by
      rw [norm_mul, norm_mul, mul_assoc]
      have hnn : 0 ≤ ‖φ z.1‖ * ‖ψ z'.1‖ := by positivity
      by_cases hz : z.1 ∈ mk
      · by_cases hz' : z'.1 ∈ mk
        · simp only [hz, hz', ite_true]
          exact (mul_le_mul_of_nonneg_right (h1 z z') hnn).trans
            (le_add_of_nonneg_right (mul_nonneg hK2 hnn))
        · simp only [hz', ite_false, mul_zero, zero_add]
          exact mul_le_mul_of_nonneg_right (h2 z z' (Or.inr hz')) hnn
      · simp only [hz, ite_false, zero_mul, mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_right (h2 z z' (Or.inl hz)) hnn
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun z' _ => hpt z z')).trans_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsub fun z => if z ∈ mk then ‖φ z‖ else 0, hsub fun z => if z ∈ mk then ‖ψ z‖ else 0,
      hsub fun z => ‖φ z‖, hsub fun z => ‖ψ z‖, ← Finset.sum_filter, ← Finset.sum_filter]
  have hm0 : 0 ≤ m := (Nat.cast_nonneg _).trans hm
  have hn0 : 0 ≤ n := (Nat.cast_nonneg _).trans hn
  have e1 := mul_le_mul (hcs _ φ hm) (hcs _ ψ hm) (sq_nonneg _)
    (mul_nonneg hm0 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have e2 := mul_le_mul (hcs _ φ hn) (hcs _ ψ hn) (sq_nonneg _)
    (mul_nonneg hn0 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have e3 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have e4 := mul_le_mul_of_nonneg_left e1 (sq_nonneg K1)
  have e5 := mul_le_mul_of_nonneg_left e2 (sq_nonneg K2)
  refine e3.trans ?_
  nlinarith [sq_nonneg (K1 * (a * a') - K2 * (b * b'))]

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Constant of the squared cascade sum. -/
def cSq (P : ScaleParams) (C_pre C_B C_casc : ℝ) : ℝ :=
  4 * C_casc ^ 2 * C_B ^ 6 * cQ (C_pre ^ 2) (cRow P C_pre)

/-- Constant of the step bound. -/
def cStepC (P : ScaleParams) (C_pre C_B C_casc : ℝ) : ℝ :=
  cPm P ^ 2 * Real.sqrt (cKB P C_pre * cSq P C_pre C_B C_casc) + cPm P ^ 2 * cSq P C_pre C_B C_casc +
    32 * (cPm P ^ 4 / cPmin P ^ 2) * C_B ^ 4 * cQ (C_pre ^ 2) (cRow P C_pre)

lemma cSq_nonneg {C_pre C_B C_casc : ℝ} (hC : 0 < C_pre) (hCB : 0 < C_B) :
    0 ≤ cSq P C_pre C_B C_casc := by
  have := cQ_nonneg (sq_nonneg C_pre) (cRow_pos P hC).le
  unfold cSq; positivity

lemma cStepC_nonneg {C_pre C_B C_casc : ℝ} (hC : 0 < C_pre) (hCB : 0 < C_B) :
    0 ≤ cStepC P C_pre C_B C_casc := by
  have := cQ_nonneg (sq_nonneg C_pre) (cRow_pos P hC).le
  have := cSq_nonneg (P := P) (C_casc := C_casc) hC hCB
  unfold cStepC; positivity

set_option maxHeartbeats 1000000 in
/-- **Form bound of one cascade.** -/
theorem casc_form_le {C_pre C_8 C_cross C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : PortPre T st C_pre) (hbr : BroadN T C_pre st) (ht1 : T.t ≤ 1)
    (hlam0 : 0 ≤ H.lam) (hlam1 : H.lam ≤ 1)
    {x : Torus3D H.L} {hx_Q0 : x ∈ T.Q_0} {mk Z : Finset (Torus3D H.L)} {V_Z S : Finset (PortIdx T)}
    {rep : Torus3D H.L → PortIdx T} {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ}
    (h : CascData T st x hx_Q0 C_pre C_8 C_cross C_B C_casc mk Z V_Z S rep C_port)
    (f : PortIdx T → ℂ) (v : Torus3D H.L → ℂ) :
    |(1 / 2 : ℝ) * ∑ a : PortIdx T, ∑ j : PortIdx T,
        cascWeight T st Z rep C_port V_Z S a j * ‖f a - f j‖ ^ 2| ≤
      cStepC P C_pre C_B C_casc * T.t ^ Freedman.sPar * tEnergy T f v := by
  classical
  have ht_pos := T.t_pos
  have hC0 : 0 < C_pre := by linarith
  have hCB0 : 0 < C_B := by linarith
  have hbd := hpre.portBd
  have hedge := hpre.edge_sum hbr f v
  have hb := tb_pos T
  have hbt : H.clock 0 * T.t ≤ T.t := mul_le_of_le_one_left ht_pos.le (H.clock_le_one 0)
  have hdup := portSite_fiber_card_le_two T
  have hPm := cPm_pos P
  have hPmin := cPmin_pos P
  have hKB := cKB_pos P hC0
  have hcQ := cQ_nonneg (sq_nonneg C_pre) (cRow_pos P hC0).le
  have hcSq := cSq_nonneg (P := P) (C_casc := C_casc) hC0 hCB0
  set T0 := tilePortT T st with hT0
  set P0 := tilePortP T st with hP0
  set E := tEnergy T f v
  have hE : 0 ≤ E := splitEnergy_nonneg (portSite T) hb f v
  set q0 := cQ (C_pre ^ 2) (cRow P C_pre) with hq0
  set G := T.t ^ Freedman.sPar with hG
  have hG0 : 0 < G := Real.rpow_pos_of_pos ht_pos _
  have hG1 : G ≤ 1 := Real.rpow_le_one ht_pos.le ht1 (by unfold Freedman.sPar; norm_num)
  have hG2 : G ^ 2 = T.t ^ (2 * Freedman.sPar) := by
    rw [hG, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; congr 1; push_cast; ring
  set τ := T.t ^ (-3 * Freedman.uPar) with hτ
  have hτ1 : 1 ≤ τ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1
    (by unfold Freedman.uPar; norm_num)
  have hτ6 : τ ^ 6 * T.t ≤ G ^ 2 := by
    rw [hG2, hτ, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
    conv_lhs => rw [← Real.rpow_one T.t, ← Real.rpow_mul ht_pos.le, one_mul, ← Real.rpow_add ht_pos]
    exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1
      (by unfold Freedman.sPar Freedman.uPar; norm_num)
  have h16 : T.t ^ (1 / 6 : ℝ) ≤ 1 := Real.rpow_le_one ht_pos.le ht1 (by norm_num)
  set g1 := (T.t ^ (Freedman.betaPar * Freedman.uPar)) ^ 2 with hg1
  have hg1' : g1 = T.t ^ (2 * (Freedman.betaPar * Freedman.uPar)) := by
    rw [hg1, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; congr 1; push_cast; ring
  have hg1le : g1 ≤ G ^ 2 := by
    rw [hg1', hG2]
    exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1
      (by unfold Freedman.sPar Freedman.uPar Freedman.betaPar; norm_num)
  have hg1one : g1 ≤ 1 := hg1le.trans (pow_le_one₀ hG0.le hG1)
  have hg16 : T.t ^ (1 / 6 : ℝ) ≤ g1 := by
    rw [hg1']
    exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1
      (by unfold Freedman.uPar Freedman.betaPar; norm_num)
  let Zm := Z.filter (· ∈ mk)
  have hZm : (Zm.card : ℝ) ≤ C_B := le_trans (by
    exact_mod_cast Finset.card_le_card fun z hz => (Finset.mem_filter.mp hz).2) h.mk_card
  -- products of rows
  have hQm := cluster_quad_le hbd (portSite T) hdup hb hbt hg1one hg16 f v Zm rep S
    (sq_nonneg C_pre) hCB hZm (fun i hi z hz => by
      have h1 := h.mkT i ((h.S_iff i).mp hi).2 z (Finset.mem_filter.mp hz).2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      refine h2.trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt ht_pos.le]; ring)
  have hent1 : ∀ i j, ‖T0 i j‖ ^ 2 ≤ C_pre ^ 2 * (T.t * 1) := fun i j => by
    rw [mul_one]; exact hbd.ent i j
  have hQz := cluster_quad_le hbd (portSite T) hdup hb hbt le_rfl h16 f v Z rep S
    (sq_nonneg C_pre) (one_le_mul_of_one_le_of_one_le hCB hτ1) h.Z_card fun i _ z _ => hent1 i _
  have hQv := cluster_quad_le hbd (portSite T) hdup hb hbt le_rfl h16 f v V_Z id S
    (sq_nonneg C_pre) (by nlinarith : (1 : ℝ) ≤ 2 * C_B * τ) h.VZ_card fun i _ z _ => hent1 i _
  -- squared cascade sum
  set κ := C_casc * (H.lam / Real.sqrt T.t) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ2 : κ ^ 2 * T.t ≤ C_casc ^ 2 := by
    rw [hκ, mul_pow, div_pow, Real.sq_sqrt ht_pos.le]
    have h1 : C_casc ^ 2 * (H.lam ^ 2 / T.t) * T.t = C_casc ^ 2 * H.lam ^ 2 := by field_simp
    rw [h1]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hlam0 hlam1)
  have hSsq : ∀ a j, ‖cascS T st Z rep C_port a j‖ ^ 2 ≤
      2 * (κ * C_B) ^ 2 * ((∑ z ∈ Zm, ‖T0 a (rep z)‖ ^ 2) * ∑ z ∈ Zm, ‖T0 (rep z) j‖ ^ 2) +
      2 * (C_casc * (C_B * τ)) ^ 2 * ((∑ z ∈ Z, ‖T0 a (rep z)‖ ^ 2) * ∑ z ∈ Z, ‖T0 (rep z) j‖ ^ 2) :=
    fun a j => dbl_sum_sq_le Z mk C_port (by linarith) h.C_any h.C_unm hZm h.Z_card
      (fun z => T0 a (rep z)) fun z => T0 (rep z) j
  let σ : PortIdx T → PortIdx T → ℝ := fun a j =>
    if a ∈ S ∧ j ∈ S then ‖cascS T st Z rep C_port a j‖ else 0
  have hσ0 : ∀ a j, 0 ≤ σ a j := fun a j => by
    dsimp only [σ]; split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have hQtot : ∑ a, ∑ j, σ a j ^ 2 * ‖f a - f j‖ ^ 2 ≤ cSq P C_pre C_B C_casc * G ^ 2 * E := by
    have h1 : ∑ a, ∑ j, σ a j ^ 2 * ‖f a - f j‖ ^ 2 ≤
        2 * (κ * C_B) ^ 2 * (C_B ^ 4 * q0 * (T.t * g1 * E)) +
        2 * (C_casc * (C_B * τ)) ^ 2 * ((C_B * τ) ^ 4 * q0 * (T.t * 1 * E)) := by
      have h2 := add_le_add (mul_le_mul_of_nonneg_left hQm (by positivity : 0 ≤ 2 * (κ * C_B) ^ 2))
        (mul_le_mul_of_nonneg_left hQz (by positivity : 0 ≤ 2 * (C_casc * (C_B * τ)) ^ 2))
      refine le_trans ?_ h2
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [σ]
      split_ifs
      · have h3 := mul_le_mul_of_nonneg_right (hSsq a j) (sq_nonneg ‖f a - f j‖)
        simp only [← Finset.mul_sum] at h3 ⊢
        linarith
      · simp
    refine h1.trans ?_
    have h3 : 2 * (κ * C_B) ^ 2 * (C_B ^ 4 * q0 * (T.t * g1 * E)) ≤
        2 * C_casc ^ 2 * C_B ^ 6 * q0 * G ^ 2 * E := by
      have h4 := mul_le_mul hκ2 hg1le (by positivity) (sq_nonneg _)
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * C_B ^ 6 * q0 * E)
      linarith
    have h6 : 2 * (C_casc * (C_B * τ)) ^ 2 * ((C_B * τ) ^ 4 * q0 * (T.t * 1 * E)) ≤
        2 * C_casc ^ 2 * C_B ^ 6 * q0 * G ^ 2 * E := by
      have h5 := mul_le_mul_of_nonneg_left hτ6 (by positivity : 0 ≤ 2 * C_casc ^ 2 * C_B ^ 6 * q0 * E)
      linarith
    unfold cSq
    linarith
  have hlin : ∑ a, ∑ j, ‖T0 a j‖ * σ a j * ‖f a - f j‖ ^ 2 ≤
      Real.sqrt (cKB P C_pre * cSq P C_pre C_B C_casc) * G * E := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (PortIdx T × PortIdx T))
      (fun y => ‖T0 y.1 y.2‖ * ‖f y.1 - f y.2‖) (fun y => σ y.1 y.2 * ‖f y.1 - f y.2‖)
    simp only [Fintype.sum_prod_type, mul_pow] at hcs
    have h1 : ∑ a, ∑ j, ‖T0 a j‖ * σ a j * ‖f a - f j‖ ^ 2 =
        ∑ a, ∑ j, ‖T0 a j‖ * ‖f a - f j‖ * (σ a j * ‖f a - f j‖) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have h2 : (∑ a, ∑ j, ‖T0 a j‖ * ‖f a - f j‖ * (σ a j * ‖f a - f j‖)) ^ 2 ≤
        (cKB P C_pre * E) * (cSq P C_pre C_B C_casc * G ^ 2 * E) :=
      hcs.trans (mul_le_mul hedge hQtot
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
    have h3 := Real.abs_le_sqrt h2
    refine (le_abs_self _).trans (h3.trans_eq ?_)
    rw [show (cKB P C_pre * E) * (cSq P C_pre C_B C_casc * G ^ 2 * E) =
      (cKB P C_pre * cSq P C_pre C_B C_casc) * (G * E) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  -- Schur bridge
  let Wv : PortIdx T → PortIdx T → ℝ := fun a j =>
    if a ∈ S ∧ j ∈ S then (∑ z ∈ V_Z, ‖T0 a (id z)‖ ^ 2) * (∑ z ∈ V_Z, ‖T0 (id z) j‖ ^ 2) else 0
  have hWv : ∑ a, ∑ j, Wv a j * ‖f a - f j‖ ^ 2 ≤ 16 * C_B ^ 4 * q0 * G * E := by
    refine hQv.trans ?_
    have h1 : τ ^ 4 * T.t ≤ G := by
      have h2 : τ ^ 4 ≤ τ ^ 6 := pow_le_pow_right₀ hτ1 (by norm_num)
      have h3 : G ^ 2 ≤ G := by rw [sq]; exact mul_le_of_le_one_left hG0.le hG1
      exact (mul_le_mul_of_nonneg_right h2 ht_pos.le).trans (hτ6.trans h3)
    have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 * C_B ^ 4 * q0 * E)
    change (2 * C_B * τ) ^ 4 * q0 * (T.t * 1 * E) ≤ _
    linarith
  have hPP : ∀ a j, P0 a * P0 j ≤ cPm P ^ 2 := fun a j => by
    rw [sq]; exact mul_le_mul (hbd.P_le a) (hbd.P_le j) (hbd.P_nn j) hPm.le
  have hPP0 : ∀ a j, 0 ≤ P0 a * P0 j := fun a j => mul_nonneg (hbd.P_nn a) (hbd.P_nn j)
  have hsch : ∀ a j, |cascSchur T st V_Z a j| ≤ 4 * (cPm P ^ 4 / cPmin P ^ 2) *
      ((∑ z ∈ V_Z, ‖T0 a (id z)‖ ^ 2) * (∑ z ∈ V_Z, ‖T0 (id z) j‖ ^ 2)) := fun a j => by
    unfold cascSchur
    dsimp only
    rw [abs_neg]
    have hterm : ∀ u w : {v // v ∈ V_Z},
        |P0 a * P0 u.1 * TrialUpdates.entryF T0 a u.1 *
          ((Matrix.of fun u v : {v // v ∈ V_Z} => TrialUpdates.graphLaplacian (fun a b =>
            P0 a * P0 b * TrialUpdates.entryF T0 a b) u.1 v.1 : Matrix _ _ ℝ)⁻¹ u w) *
          (P0 w.1 * P0 j * TrialUpdates.entryF T0 w.1 j)| ≤
        4 * (cPm P ^ 4 / cPmin P ^ 2) * (‖T0 a u.1‖ ^ 2 * ‖T0 w.1 j‖ ^ 2) := fun u w => by
      have h1 := h.D_inv u w
      have hF : ∀ a b, 0 ≤ TrialUpdates.entryF T0 a b := fun _ _ => sq_nonneg _
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (hPP0 a u.1) (hF a u.1)),
        abs_of_nonneg (mul_nonneg (hPP0 w.1 j) (hF w.1 j))]
      have e1 : P0 a * P0 u.1 * TrialUpdates.entryF T0 a u.1 ≤ cPm P ^ 2 * ‖T0 a u.1‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hPP a u.1) (sq_nonneg _)
      have e2 : P0 w.1 * P0 j * TrialUpdates.entryF T0 w.1 j ≤ cPm P ^ 2 * ‖T0 w.1 j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hPP w.1 j) (sq_nonneg _)
      have e3 := mul_le_mul (mul_le_mul e1 h1 (abs_nonneg _) (by positivity)) e2
        (mul_nonneg (hPP0 w.1 j) (hF w.1 j)) (by positivity)
      refine e3.trans_eq ?_
      change _ * (4 / cPmin P ^ 2) * _ = _
      ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => hterm u w)).trans_eq ?_)
    simp only [← Finset.mul_sum, ← Finset.sum_mul, id]
    rw [Finset.sum_coe_sort V_Z fun z => ‖T0 a z‖ ^ 2, Finset.sum_coe_sort V_Z fun z => ‖T0 z j‖ ^ 2]
  -- pointwise bound
  have hpt : ∀ a j, |cascWeight T st Z rep C_port V_Z S a j * ‖f a - f j‖ ^ 2| ≤
      2 * cPm P ^ 2 * (‖T0 a j‖ * σ a j * ‖f a - f j‖ ^ 2) +
      cPm P ^ 2 * (σ a j ^ 2 * ‖f a - f j‖ ^ 2) +
      4 * (cPm P ^ 4 / cPmin P ^ 2) * (Wv a j * ‖f a - f j‖ ^ 2) := fun a j => by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f a - f j‖)]
    have h1 : |cascWeight T st Z rep C_port V_Z S a j| ≤ 2 * cPm P ^ 2 * (‖T0 a j‖ * σ a j) +
        cPm P ^ 2 * σ a j ^ 2 + 4 * (cPm P ^ 4 / cPmin P ^ 2) * Wv a j := by
      unfold cascWeight
      dsimp only [σ, Wv]
      by_cases hS : a ∈ S ∧ j ∈ S
      · simp only [ite_eq_left hS]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (hsch a j))
        · rw [abs_mul, abs_of_nonneg (hPP0 a j), abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
          have h2 : |(star (T0 a j) * cascS T st Z rep C_port a j).re| ≤
              ‖T0 a j‖ * ‖cascS T st Z rep C_port a j‖ :=
            (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
          have h3 := mul_le_mul (hPP a j) (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2))
            (by positivity) (by positivity)
          exact h3.trans_eq (by ring)
        · rw [abs_mul, abs_of_nonneg (hPP0 a j), abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_right (hPP a j) (sq_nonneg _)
      · simp only [ite_eq_right hS]; simp
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (by ring)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsum := (Finset.abs_sum_le_sum_abs (fun a => ∑ j, cascWeight T st Z rep C_port V_Z S a j *
    ‖f a - f j‖ ^ 2) Finset.univ).trans (Finset.sum_le_sum fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hpt a j))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have e1 := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 2 * cPm P ^ 2)
  have e2 := mul_le_mul_of_nonneg_left hQtot (by positivity : 0 ≤ cPm P ^ 2)
  have e3 := mul_le_mul_of_nonneg_left hWv (by positivity : 0 ≤ 4 * (cPm P ^ 4 / cPmin P ^ 2))
  have e4 : cPm P ^ 2 * (cSq P C_pre C_B C_casc * G ^ 2 * E) ≤
      2 * (cPm P ^ 2 * cSq P C_pre C_B C_casc * G * E) := by
    have h3 : G ^ 2 ≤ 2 * G := by nlinarith
    have := mul_le_mul_of_nonneg_left h3
      (by positivity : 0 ≤ cPm P ^ 2 * cSq P C_pre C_B C_casc * E)
    linarith
  unfold cStepC
  rw [← hq0]
  linarith

/-- **Step bound** for every outcome of a reversal. -/
theorem casc_out_step {C_pre C_8 C_cross C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : PortPre T st C_pre) (hbr : BroadN T C_pre st) (ht1 : T.t ≤ 1)
    (hlam0 : 0 ≤ H.lam) (hlam1 : H.lam ≤ 1) {x : Torus3D H.L} {hx_Q0 : x ∈ T.Q_0} {c : ℂ} {e2 : Prop}
    {D : Matrix (PortIdx T) (PortIdx T) ℂ}
    (h : CascOut T st x hx_Q0 C_pre C_8 C_cross C_B C_casc c e2 D) :
    Dᴴ = D ∧ ‖D‖ ≤ cStepC P C_pre C_B C_casc * T.t ^ Freedman.sPar := by
  have hB : 0 ≤ cStepC P C_pre C_B C_casc * T.t ^ Freedman.sPar :=
    mul_nonneg (cStepC_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg T.t_pos.le _)
  rcases h with ⟨_, h0⟩ | ⟨mk, Z, V_Z, S, rep, C_port, hd, hD, _⟩
  · rw [h0, Matrix.conjTranspose_zero, norm_zero]; exact ⟨rfl, hB⟩
  · rw [hD]
    exact ⟨rieszN_isHermitian T hd.w_symm, rieszN_opNorm_le_of_form T hd.w_symm hB
      fun f v => casc_form_le hC_pre hCB hCc hpre hbr ht1 hlam0 hlam1 hd f v⟩

end

end Anderson3D.GapALCasc
