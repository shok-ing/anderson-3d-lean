import Anderson3D.GapALDriftForm
import Anderson3D.GapALCascSum

/-!
# Part A, channel `L`: drift of the cascades

`casc_drift_le`: the averaged difference between the reversals and their single slots, at one
prestate, in the new Riesz basis.
-/

namespace Anderson3D.GapALCasc

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapAL
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- `singleSlotLWeight` without the mass conditions. -/
lemma PortPre.singleSlot_eq {T : TileConfig P H s l} {C_pre : ℝ} {st : TileExecState P H T}
    (hpre : PortPre T st C_pre) (p : PortIdx T) (c : ℂ) (D_xx : ℝ) :
    singleSlotLWeight T st p c D_xx =
      slotW (tilePortT T st) (tilePortP T st) p c (‖c‖ ^ 2 - tilePortP T st p ^ 2 / D_xx) := by
  have hm : ∀ a, ¬ 0 < tilePortMass2 T st a → tilePortMass2 T st a = 0 := fun a ha =>
    le_antisymm (not_lt.mp ha) (hpre.bounds a).1
  funext a b
  unfold singleSlotLWeight slotW
  by_cases ha : 0 < tilePortMass2 T st a
  · by_cases hb : 0 < tilePortMass2 T st b
    · simp only [ha, hb, true_and, TrialUpdates.entryF]
    · rw [ite_eq_right fun h => hb h.2.1]
      have h0 : tilePortT T st p b = 0 := tilePortT_eq_zero_of_mass_zero (Or.inr (hm b hb))
      simp [h0]
  · rw [ite_eq_right fun h => ha h.1]
    have h0 : tilePortT T st a p = 0 := tilePortT_eq_zero_of_mass_zero (Or.inl (hm a ha))
    simp [h0]

/-! ### Port matrix of a cascade -/

/-- The port coefficients as a matrix on all ports. -/
def portM {T : TileConfig P H s l} {Z : Finset (Torus3D H.L)} (rep : Torus3D H.L → PortIdx T)
    (C : {z // z ∈ Z} → {z // z ∈ Z} → ℂ) : Matrix (PortIdx T) (PortIdx T) ℂ := fun q q' =>
  ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z},
    C z z' * ((if rep z.1 = q then 1 else 0) * (if rep z'.1 = q' then 1 else 0))

lemma portM_sum {T : TileConfig P H s l} {Z : Finset (Torus3D H.L)} (rep : Torus3D H.L → PortIdx T)
    (C : {z // z ∈ Z} → {z // z ∈ Z} → ℂ) (st : TileExecState P H T) (a j : PortIdx T) :
    ∑ q, ∑ q', tilePortT T st a q * portM rep C q q' * tilePortT T st q' j =
      cascS T st Z rep C a j := by
  have h1 : ∀ z z' : {z // z ∈ Z}, C z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) j =
      ∑ q, ∑ q', tilePortT T st a q *
        (C z z' * ((if rep z.1 = q then 1 else 0) * (if rep z'.1 = q' then 1 else 0))) *
          tilePortT T st q' j := fun z z' => by
    rw [Finset.sum_eq_single (rep z.1), Finset.sum_eq_single (rep z'.1)]
    · rw [ite_eq_left rfl, ite_eq_left rfl]; ring
    · intro q' _ h; simp [h.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro q _ h; simp [h.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold cascS
  simp only [h1]
  unfold portM
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun q _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_congr rfl fun q _ => Finset.sum_comm, Finset.sum_comm]

lemma portM_cases {T : TileConfig P H s l} {Z : Finset (Torus3D H.L)} {rep : Torus3D H.L → PortIdx T}
    (hrep : ∀ z ∈ Z, portSite T (rep z) = z) (C : {z // z ∈ Z} → {z // z ∈ Z} → ℂ)
    (q q' : PortIdx T) :
    (∃ z z' : {z // z ∈ Z}, rep z.1 = q ∧ rep z'.1 = q' ∧ portM rep C q q' = C z z') ∨
      portM rep C q q' = 0 := by
  have hinj : ∀ z z' : {z // z ∈ Z}, rep z.1 = rep z'.1 → z = z' := fun z z' h => by
    have := congrArg (portSite T) h
    rw [hrep _ z.2, hrep _ z'.2] at this
    exact Subtype.ext this
  by_cases h1 : ∃ z : {z // z ∈ Z}, rep z.1 = q
  · by_cases h2 : ∃ z' : {z // z ∈ Z}, rep z'.1 = q'
    · obtain ⟨z, hz⟩ := h1
      obtain ⟨z', hz'⟩ := h2
      refine Or.inl ⟨z, z', hz, hz', ?_⟩
      unfold portM
      rw [Finset.sum_eq_single z, Finset.sum_eq_single z']
      · simp [hz, hz']
      · intro w _ hw
        rw [ite_eq_right (t := (1 : ℂ)) (e := 0) (c := rep w.1 = q') fun h => hw (hinj w z' (h.trans hz'.symm))]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro w _ hw
        refine Finset.sum_eq_zero fun w' _ => ?_
        rw [ite_eq_right (t := (1 : ℂ)) (e := 0) (c := rep w.1 = q) fun h => hw (hinj w z (h.trans hz.symm))]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Or.inr (Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun z' _ => ?_)
      rw [ite_eq_right (t := (1 : ℂ)) (e := 0) (c := rep z'.1 = q') fun h => h2 ⟨z', h⟩]; simp
  · refine Or.inr (Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun z' _ => ?_)
    rw [ite_eq_right (t := (1 : ℂ)) (e := 0) (c := rep z.1 = q) fun h => h1 ⟨z, h⟩]; simp

lemma cascWeight_eq_cascW (T : TileConfig P H s l) (st : TileExecState P H T)
    (Z : Finset (Torus3D H.L)) (rep : Torus3D H.L → PortIdx T) (C : {z // z ∈ Z} → {z // z ∈ Z} → ℂ)
    (V_Z S : Finset (PortIdx T)) (a j : PortIdx T) :
    cascWeight T st Z rep C V_Z S a j =
      cascW (tilePortT T st) (tilePortP T st) S (portM rep C) (cascSchur T st V_Z) a j := by
  unfold cascWeight cascW linW
  rw [portM_sum]
  split_ifs <;> simp

/-- Constant of the Schur kernel. -/
def cSchK (P : ScaleParams) : ℝ := cPm P ^ 4 * (4 / cPmin P ^ 2)

lemma cascSchur_abs_le {T : TileConfig P H s l} {C_pre : ℝ} {st : TileExecState P H T}
    (hpre : PortPre T st C_pre) (V_Z : Finset (PortIdx T))
    (hD_inv :
      let w0 : PortIdx T → PortIdx T → ℝ := fun a b =>
        tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
      let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
      let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
      ∀ a b : {v // v ∈ V_Z}, |MD⁻¹ a b| ≤ 4 / P_min ^ 2) (a j : PortIdx T) :
    |cascSchur T st V_Z a j| ≤
      cSchK P * (vPsi (tilePortT T st) V_Z a * vPsi (tilePortT T st) V_Z j) := by
  have hB := hpre.portBd
  have hPm := cPm_pos P
  have hPmin := cPmin_pos P
  dsimp only at hD_inv
  have hw : ∀ a b, |tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b| ≤
      cPm P ^ 2 * ‖tilePortT T st a b‖ ^ 2 := fun a b => by
    have h1 : 0 ≤ tilePortP T st a * tilePortP T st b := mul_nonneg (hB.P_nn a) (hB.P_nn b)
    have h2 : tilePortP T st a * tilePortP T st b ≤ cPm P ^ 2 := by
      rw [sq]; exact mul_le_mul (hB.P_le a) (hB.P_le b) (hB.P_nn b) hPm.le
    unfold TrialUpdates.entryF
    rw [abs_of_nonneg (mul_nonneg h1 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hs1 : vPsi (tilePortT T st) V_Z a = ∑ u : {v // v ∈ V_Z}, ‖tilePortT T st a u.1‖ ^ 2 :=
    (Finset.sum_coe_sort V_Z fun q => ‖tilePortT T st a q‖ ^ 2).symm
  have hs2 : vPsi (tilePortT T st) V_Z j = ∑ u : {v // v ∈ V_Z}, ‖tilePortT T st j u.1‖ ^ 2 :=
    (Finset.sum_coe_sort V_Z fun q => ‖tilePortT T st j q‖ ^ 2).symm
  unfold cascSchur
  rw [abs_neg, hs1, hs2, Finset.sum_mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [abs_mul, abs_mul]
  have h3 := mul_le_mul (mul_le_mul (hw a u.1) (hD_inv u v) (abs_nonneg _) (by positivity)) (hw v.1 j)
    (abs_nonneg _) (by positivity)
  refine h3.trans_eq ?_
  rw [hB.sym j v.1]
  unfold cSchK cPmin
  ring

/-! ### One reversal minus its single slot -/

/-- Constant of the error of one reversal. -/
def cErr (P : ScaleParams) (C_pre C_B C_casc : ℝ) : ℝ :=
  4 * C_B ^ 2 * (6 * cPm P ^ 2 * (C_casc * C_pre) * (4 + 2 * cRow P C_pre) +
      cPm P ^ 2 * (C_casc * C_pre) ^ 2 * (4 + 4 * cRow P C_pre)) +
    (64 * C_B ^ 4 * cPm P ^ 2 * C_casc ^ 2 + 2 * C_B * (2 * cPm P ^ 2 + cSchK P)) *
      (6 * cRow P C_pre + 3 * cRow P C_pre ^ 2)

lemma cErr_nonneg {C_pre C_B C_casc : ℝ} (hC : 0 < C_pre) (hCB : 0 < C_B) (hCc : 0 < C_casc) :
    0 ≤ cErr P C_pre C_B C_casc := by
  have := cPm_pos P
  have := cPmin_pos P
  have := cRow_pos P hC
  unfold cErr cSchK; positivity

/-- The numeric constant in `cascW_err_form_le`. -/
private lemma err_const_le {C_pre C_B C_casc R Pm k t lam m ζ η X : ℝ} (hC : 0 < C_pre)
    (hCB : 1 ≤ C_B) (hCc : 0 < C_casc) (hR : 0 ≤ R) (hk : 0 ≤ k) (ht : 0 < t)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hm : 1 ≤ m) (hζ : ζ = C_casc * (lam / Real.sqrt t))
    (hX0 : 0 ≤ X) (hX : η ^ 2 + 2 * ζ * η ≤ 8 * C_casc ^ 2 * C_B * m * X) :
    6 * Pm ^ 2 * ζ * ((2 * C_B * m) ^ 2 * (Real.sqrt (C_pre ^ 2 * t) * (4 + 2 * R))) +
        Pm ^ 2 * ζ ^ 2 * ((2 * C_B * m) ^ 2 * (C_pre ^ 2 * t * (4 + 4 * R))) +
        (Pm ^ 2 * ((2 * C_B * m) ^ 2 * (η ^ 2 + 2 * ζ * η) + 2) + k) *
          (2 * C_B * m * (6 * R + 3 * R ^ 2)) ≤
      (4 * C_B ^ 2 * (6 * Pm ^ 2 * (C_casc * C_pre) * (4 + 2 * R) +
          Pm ^ 2 * (C_casc * C_pre) ^ 2 * (4 + 4 * R)) +
        (64 * C_B ^ 4 * Pm ^ 2 * C_casc ^ 2 + 2 * C_B * (2 * Pm ^ 2 + k)) * (6 * R + 3 * R ^ 2)) *
        (m ^ 4 * (1 + X)) := by
  have hsq := Real.sqrt_pos.mpr ht
  have hCB0 : 0 < C_B := by linarith
  have hm0 : 0 < m := by linarith
  have e0 : Real.sqrt (C_pre ^ 2 * t) = C_pre * Real.sqrt t := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC.le]
  have e1 : ζ * Real.sqrt (C_pre ^ 2 * t) ≤ C_casc * C_pre := by
    rw [e0, hζ]
    calc _ = C_casc * C_pre * lam := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hlam1
  have e2 : ζ ^ 2 * (C_pre ^ 2 * t) ≤ (C_casc * C_pre) ^ 2 := by
    have h0 : 0 ≤ ζ * Real.sqrt (C_pre ^ 2 * t) := by rw [hζ]; positivity
    have h1 := pow_le_pow_left₀ h0 e1 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
  have m1 : 1 ≤ m ^ 4 * (1 + X) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) (by linarith)
  have hmm : m ^ 2 ≤ m ^ 4 * (1 + X) :=
    (pow_le_pow_right₀ hm (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hm1 : m ≤ m ^ 4 * (1 + X) :=
    (le_self_pow₀ hm (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hmX : m ^ 4 * X ≤ m ^ 4 * (1 + X) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  set Y := m ^ 4 * (1 + X)
  have a1 : 6 * Pm ^ 2 * ζ * ((2 * C_B * m) ^ 2 * (Real.sqrt (C_pre ^ 2 * t) * (4 + 2 * R))) ≤
      4 * C_B ^ 2 * (6 * Pm ^ 2 * (C_casc * C_pre) * (4 + 2 * R)) * Y := by
    calc _ = 24 * C_B ^ 2 * Pm ^ 2 * (4 + 2 * R) * ((ζ * Real.sqrt (C_pre ^ 2 * t)) * m ^ 2) := by ring
      _ ≤ 24 * C_B ^ 2 * Pm ^ 2 * (4 + 2 * R) * ((C_casc * C_pre) * Y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul e1 hmm (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  have a2 : Pm ^ 2 * ζ ^ 2 * ((2 * C_B * m) ^ 2 * (C_pre ^ 2 * t * (4 + 4 * R))) ≤
      4 * C_B ^ 2 * (Pm ^ 2 * (C_casc * C_pre) ^ 2 * (4 + 4 * R)) * Y := by
    calc _ = 4 * C_B ^ 2 * Pm ^ 2 * (4 + 4 * R) * ((ζ ^ 2 * (C_pre ^ 2 * t)) * m ^ 2) := by ring
      _ ≤ 4 * C_B ^ 2 * Pm ^ 2 * (4 + 4 * R) * ((C_casc * C_pre) ^ 2 * Y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul e2 hmm (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  have a3 : Pm ^ 2 * ((2 * C_B * m) ^ 2 * (η ^ 2 + 2 * ζ * η)) * (2 * C_B * m * (6 * R + 3 * R ^ 2)) ≤
      64 * C_B ^ 4 * Pm ^ 2 * C_casc ^ 2 * (6 * R + 3 * R ^ 2) * Y := by
    calc _ = 8 * C_B ^ 3 * Pm ^ 2 * (6 * R + 3 * R ^ 2) * m ^ 3 * (η ^ 2 + 2 * ζ * η) := by ring
      _ ≤ 8 * C_B ^ 3 * Pm ^ 2 * (6 * R + 3 * R ^ 2) * m ^ 3 * (8 * C_casc ^ 2 * C_B * m * X) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ = 64 * C_B ^ 4 * Pm ^ 2 * C_casc ^ 2 * (6 * R + 3 * R ^ 2) * (m ^ 4 * X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmX (by positivity)
  have a4 : (2 * Pm ^ 2 + k) * (2 * C_B * m * (6 * R + 3 * R ^ 2)) ≤
      2 * C_B * (2 * Pm ^ 2 + k) * (6 * R + 3 * R ^ 2) * Y := by
    calc _ = 2 * C_B * (2 * Pm ^ 2 + k) * (6 * R + 3 * R ^ 2) * m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm1 (by positivity)
  linarith

open Classical in
/-- **One reversal minus its single slot.** -/
theorem casc_slot_err {C_pre C_8 C_cross C_B C_casc : ℝ} (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc)
    {T : TileConfig P H s l} {st : TileExecState P H T} (hpre : PortPre T st C_pre)
    (ht1 : T.t ≤ 1) (hlam0 : 0 < H.lam) (hlam1 : H.lam ≤ 1) {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0)
    {c : ℂ} (hc : ‖c‖ ≤ C_casc * (H.lam / Real.sqrt T.t)) {D_xx : ℝ}
    (hD : |tilePortP T st (bitPortOf T x hx_Q0) ^ 2 / D_xx| ≤ 2) {e2 : Prop}
    {D : Matrix (PortIdx T) (PortIdx T) ℂ}
    (hout : CascOut T st x hx_Q0 C_pre C_8 C_cross C_B C_casc c e2 D) :
    ∃ (W : PortIdx T → PortIdx T → ℝ) (Δ : Matrix (PortIdx T) (PortIdx T) ℂ),
      D = rieszN T W ∧ (∀ a b, W b a = W a b) ∧
      (∀ q q', ‖Δ q q'‖ ≤ if q ∈ ballPorts T x ∧ q' ∈ ballPorts T x then
        (if e2 then 2 * (C_casc * (H.lam / Real.sqrt T.t))
          else C_casc * (C_B * T.t ^ (-3 * Freedman.uPar))) else 0) ∧
      ∀ f : PortIdx T → ℂ, |∑ a, ∑ j, (W a j - singleSlotLWeight T st (bitPortOf T x hx_Q0) c D_xx a j -
          linW (tilePortT T st) (tilePortP T st) Δ a j) * ‖f a - f j‖ ^ 2| ≤
        cErr P C_pre C_B C_casc * ((T.t ^ (-3 * Freedman.uPar)) ^ 4 *
          (1 + if e2 then H.lam ^ 2 / T.t else H.lam / Real.sqrt T.t)) *
          TrialUpdates.localEnergyB (TrialUpdates.entryF (tilePortT T st)) (ballPorts T x) f := by
  have ht_pos := T.t_pos
  have hsq := Real.sqrt_pos.mpr ht_pos
  have hC_pos := hpre.hC_pos
  have hB := hpre.portBd
  have hR := cRow_pos P hC_pos
  have hCB0 : 0 < C_B := by linarith
  have hCc0 : 0 < C_casc := by linarith
  have hk : 0 ≤ cSchK P := by
    have := cPm_pos P; have := cPmin_pos P; unfold cSchK; positivity
  have hF : ∀ i j, 0 ≤ TrialUpdates.entryF (tilePortT T st) i j := fun _ _ => sq_nonneg _
  set p := bitPortOf T x hx_Q0 with hp
  set m := T.t ^ (-3 * Freedman.uPar) with hm
  have hm1 : 1 ≤ m :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
  set ζ := C_casc * (H.lam / Real.sqrt T.t) with hζ
  have hζ0 : 0 < ζ := by positivity
  have hpx : portSite T p = x := portSite_bitPortOf T x hx_Q0
  have hpball : p ∈ ballPorts T x := by
    rw [mem_ballPorts, hpx, torusLinfDist_self]; exact Nat.zero_le _
  have hn1 : 1 ≤ 2 * C_B * m := by nlinarith
  have hsq2 : (H.lam / Real.sqrt T.t) ^ 2 = H.lam ^ 2 / T.t := by
    rw [div_pow, Real.sq_sqrt ht_pos.le]
  -- common part
  have key : ∀ (V S : Finset (PortIdx T)) (M : Matrix (PortIdx T) (PortIdx T) ℂ)
      (Q : PortIdx T → PortIdx T → ℝ), p ∈ V → V ⊆ ballPorts T x → (V.card : ℝ) ≤ 2 * C_B * m →
      (∀ a ∈ S, a ∉ V) → (∀ a j, tilePortT T st a j ≠ 0 → a ∉ S → a ∈ V) →
      (∀ q q', (q ∉ V ∨ q' ∉ V) → M q q' = 0) →
      (∀ q q', ‖dM M p c q q'‖ ≤ 2 * ζ) →
      (¬ e2 → ∀ q q', ‖dM M p c q q'‖ ≤ C_casc * (C_B * m)) →
      (∀ a j, |Q a j| ≤ cSchK P * (vPsi (tilePortT T st) V a * vPsi (tilePortT T st) V j)) →
      (∀ q q', ‖dM M p c q q'‖ ≤ if q ∈ ballPorts T x ∧ q' ∈ ballPorts T x then
        (if e2 then 2 * ζ else C_casc * (C_B * m)) else 0) ∧
      ∀ f : PortIdx T → ℂ, |∑ a, ∑ j, (cascW (tilePortT T st) (tilePortP T st) S M Q a j -
          singleSlotLWeight T st p c D_xx a j -
          linW (tilePortT T st) (tilePortP T st) (dM M p c) a j) * ‖f a - f j‖ ^ 2| ≤
        cErr P C_pre C_B C_casc * (m ^ 4 *
          (1 + if e2 then H.lam ^ 2 / T.t else H.lam / Real.sqrt T.t)) *
          TrialUpdates.localEnergyB (TrialUpdates.entryF (tilePortT T st)) (ballPorts T x) f := by
    intro V S M Q hpV hVb hVc hSV hS hs h2 h1 hQ
    constructor
    · intro q q'
      by_cases hq : q ∈ ballPorts T x ∧ q' ∈ ballPorts T x
      · rw [ite_eq_left hq]
        by_cases he : e2
        · rw [ite_eq_left he]; exact h2 q q'
        · rw [ite_eq_right he]; exact h1 he q q'
      · rw [ite_eq_right hq]
        have hq2 : q ∉ V ∨ q' ∉ V := by
          by_contra hcon
          push Not at hcon
          exact hq ⟨hVb hcon.1, hVb hcon.2⟩
        have hz : dM M p c q q' = 0 := by
          unfold dM
          rw [hs q q' hq2, ite_eq_right, sub_zero]
          rintro ⟨rfl, rfl⟩
          rcases hq2 with h | h <;> exact h hpV
        rw [hz, norm_zero]
    · intro f
      rw [hpre.singleSlot_eq]
      have hmono := localEnergyB_mono hF hVb f
      have hLB0 := localEnergyB_nonneg hF V f
      by_cases he : e2
      · rw [ite_eq_left he]
        refine (cascW_err_form_le hB hpV hSV hS hs hc h2 le_rfl hD hk hQ hVc hn1 f).trans ?_
        have hnum := err_const_le (Pm := cPm P) (R := cRow P C_pre) (k := cSchK P) (η := 2 * ζ)
          (X := H.lam ^ 2 / T.t) hC_pos hCB hCc0 hR.le hk ht_pos hlam0 hlam1 hm1 hζ (by positivity) (by
            have e1 : (2 * ζ) ^ 2 + 2 * ζ * (2 * ζ) = 8 * C_casc ^ 2 * (H.lam ^ 2 / T.t) := by
              rw [← hsq2, hζ]; ring
            rw [e1]
            have e2 : 1 ≤ C_B * m := one_le_mul_of_one_le_of_one_le hCB hm1
            have e3 : 0 ≤ 8 * C_casc ^ 2 * (H.lam ^ 2 / T.t) := by positivity
            nlinarith)
        exact mul_le_mul hnum hmono hLB0 (mul_nonneg (cErr_nonneg hC_pos hCB0 hCc0) (by positivity))
      · rw [ite_eq_right he]
        set η := min (2 * ζ) (C_casc * (C_B * m)) with hη
        have hη0 : 0 ≤ η := le_min (by positivity) (by positivity)
        refine (cascW_err_form_le hB hpV hSV hS hs hc (η := η)
          (fun q q' => le_min (h2 q q') (h1 he q q')) (min_le_left _ _) hD hk hQ hVc hn1 f).trans ?_
        have hnum := err_const_le (Pm := cPm P) (R := cRow P C_pre) (k := cSchK P) (η := η)
          (X := H.lam / Real.sqrt T.t) hC_pos hCB hCc0 hR.le hk ht_pos hlam0 hlam1 hm1 hζ
          (by positivity) (by
            have e1 : η ^ 2 ≤ 2 * ζ * η := by
              rw [sq]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hη0
            have e2 : 2 * ζ * η ≤ 2 * ζ * (C_casc * (C_B * m)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
            have e3 : 2 * ζ * (C_casc * (C_B * m)) =
                2 * C_casc ^ 2 * C_B * m * (H.lam / Real.sqrt T.t) := by rw [hζ]; ring
            have e4 : 0 ≤ C_casc ^ 2 * C_B * m * (H.lam / Real.sqrt T.t) := by positivity
            linarith)
        exact mul_le_mul hnum hmono hLB0 (mul_nonneg (cErr_nonneg hC_pos hCB0 hCc0) (by positivity))
  rcases hout with ⟨he, h0⟩ | ⟨mk, Z, V_Z, S, rep, C_port, h, hDe, hmk⟩
  · -- abort
    have hk0 := key {p} (Finset.univ.filter fun a => a ≠ p) 0 (fun _ _ => 0) (Finset.mem_singleton_self p)
      (Finset.singleton_subset_iff.mpr hpball) (by simpa using hn1) (by simp)
      (fun a j _ ha => by simpa using ha) (fun _ _ _ => rfl)
      (fun q q' => by
        unfold dM
        rw [Matrix.zero_apply, zero_sub, norm_neg]
        split_ifs
        · linarith
        · rw [norm_zero]; positivity)
      (fun hne => absurd he hne)
      (fun a j => by
        rw [abs_zero]; exact mul_nonneg hk (mul_nonneg (vPsi_nonneg _ _) (vPsi_nonneg _ _)))
    refine ⟨fun _ _ => 0, dM 0 p c, by rw [h0, rieszN_zero], fun _ _ => rfl, hk0.1, fun f => ?_⟩
    have hW : ∀ a j, cascW (tilePortT T st) (tilePortP T st) (Finset.univ.filter fun a => a ≠ p) 0
        (fun _ _ => 0) a j = 0 := fun a j => by
      unfold cascW linW; simp
    have h2 := hk0.2 f
    simp only [hW] at h2
    exact h2
  · have hrep : ∀ z ∈ Z, portSite T (rep z) = z := fun z hz => (h.rep_VZ z hz).1
    have hrx : rep x = p := h.rep_x
    have hpV : p ∈ V_Z := by rw [← hrx]; exact (h.rep_VZ x h.x_mem).2
    have hcases := portM_cases hrep C_port
    have hMb : ∀ q q', ‖portM rep C_port q q'‖ ≤ ζ := fun q q' => by
      rcases hcases q q' with ⟨z, z', _, _, he⟩ | he
      · rw [he]; exact h.C_any z z'
      · rw [he, norm_zero]; exact hζ0.le
    have hk1 := key V_Z S (portM rep C_port) (cascSchur T st V_Z) hpV
      (fun v hv => by
        rw [mem_ballPorts]; exact_mod_cast h.ball _ ((h.VZ_iff v).mp hv).1)
      (by rw [hm]; exact h.VZ_card)
      (fun a ha hv => (Finset.mem_sdiff.mp ((h.S_iff a).mp ha).2).2 ((h.VZ_iff a).mp hv).1)
      (fun a j hne ha => by
        have hmass : 0 < tilePortMass2 T st a := by
          by_contra hcon
          exact hne (tilePortT_eq_zero_of_mass_zero (Or.inl
            (le_antisymm (not_lt.mp hcon) (hpre.bounds a).1)))
        have hact := ((hpre.bounds a).2.2.2.2 hmass).2
        refine (h.VZ_iff a).mpr ⟨?_, hmass⟩
        by_contra hZ
        exact ha ((h.S_iff a).mpr ⟨hmass, Finset.mem_sdiff.mpr ⟨hact, hZ⟩⟩))
      (fun q q' hq => by
        rcases hcases q q' with ⟨z, z', hz, hz', _⟩ | he
        · exfalso
          rcases hq with hq | hq
          · exact hq (hz ▸ (h.rep_VZ _ z.2).2)
          · exact hq (hz' ▸ (h.rep_VZ _ z'.2).2)
        · exact he)
      (fun q q' => by
        unfold dM
        refine (norm_sub_le _ _).trans ?_
        have h1 : ‖(if q = p ∧ q' = p then c else 0 : ℂ)‖ ≤ ζ := by
          split_ifs
          · exact hc
          · rw [norm_zero]; exact hζ0.le
        linarith [hMb q q'])
      (fun hne q q' => by
        obtain ⟨hmkx, hcx⟩ := hmk hne
        have hZ1 : (1 : ℝ) ≤ C_B * m := one_le_mul_of_one_le_of_one_le hCB hm1
        have hzx : ∀ z : {z // z ∈ Z}, rep z.1 = p → z = ⟨x, h.x_mem⟩ := fun z hz => by
          refine Subtype.ext ?_
          rw [← hrep _ z.2, hz, hpx]
        unfold dM
        by_cases hq : q = p ∧ q' = p
        · rw [ite_eq_left hq]
          have hval : portM rep C_port q q' = C_port ⟨x, h.x_mem⟩ ⟨x, h.x_mem⟩ := by
            unfold portM
            rw [Finset.sum_eq_single ⟨x, h.x_mem⟩, Finset.sum_eq_single ⟨x, h.x_mem⟩]
            · rw [hq.1, hq.2]; simp [hrx]
            · intro w _ hw
              rw [ite_eq_right (t := (1 : ℂ)) (e := 0) (c := rep w.1 = q')
                fun h' => hw (hzx w (h'.trans hq.2))]; simp
            · intro h'; exact absurd (Finset.mem_univ _) h'
            · intro w _ hw
              refine Finset.sum_eq_zero fun w' _ => ?_
              rw [ite_eq_right (t := (1 : ℂ)) (e := 0) (c := rep w.1 = q)
                fun h' => hw (hzx w (h'.trans hq.1))]; simp
            · intro h'; exact absurd (Finset.mem_univ _) h'
          rw [hval]
          exact hcx.trans (mul_le_mul_of_nonneg_left h.Z_card hCc0.le)
        · rw [ite_eq_right hq, sub_zero]
          rcases hcases q q' with ⟨z, z', hz, hz', he⟩ | he
          · rw [he]
            refine (h.C_unm z z' ?_).trans (le_mul_of_one_le_right hCc0.le hZ1)
            rw [hmkx]
            by_contra hcon
            push Not at hcon
            have e1 := Finset.mem_singleton.mp hcon.1
            have e2 := Finset.mem_singleton.mp hcon.2
            exact hq ⟨by rw [← hz, e1, hrx], by rw [← hz', e2, hrx]⟩
          · rw [he, norm_zero]; positivity)
      (cascSchur_abs_le hpre V_Z h.D_inv)
    refine ⟨cascWeight T st Z rep C_port V_Z S, dM (portM rep C_port) p c, hDe, h.w_symm, hk1.1,
      fun f => ?_⟩
    simp only [cascWeight_eq_cascW]
    exact hk1.2 f

/-! ### Sum over the slots -/

private lemma linW_sum_smul {D : ℕ} (T0 : Matrix (Fin D) (Fin D) ℂ) (P0 : Fin D → ℝ) {κ : Type*}
    [Fintype κ] (w : κ → ℝ) (M : κ → Matrix (Fin D) (Fin D) ℂ) (a b : Fin D) :
    linW T0 P0 (fun q q' => ∑ k, (w k : ℂ) * M k q q') a b = ∑ k, w k * linW T0 P0 (M k) a b := by
  unfold linW
  have h1 : ∑ q, ∑ q', T0 a q * (∑ k, (w k : ℂ) * M k q q') * T0 q' b =
      ∑ k, (w k : ℂ) * ∑ q, ∑ q', T0 a q * M k q q' * T0 q' b := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun q _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun q' _ => by ring
  rw [h1, Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show star (T0 a b) * ((w k : ℂ) * ∑ q, ∑ q', T0 a q * M k q q' * T0 q' b) =
    (w k : ℂ) * (star (T0 a b) * ∑ q, ∑ q', T0 a q * M k q q' * T0 q' b) by ring, Complex.re_ofReal_mul]
  ring

/-- Constant of `casc_drift_le`. -/
def cDriftC (P : ScaleParams) (C_pre C_B C_casc : ℝ) : ℝ :=
  cPm P ^ 2 * cT P * (18 * C_casc * C_B) * C_B ^ 4 * (12 * cKB P C_pre + 288 * cRow P C_pre) +
    20 * C_B * cErr P C_pre C_B C_casc * ((cKB P C_pre + 288) * C_B ^ 4)

lemma cDriftC_nonneg {C_pre C_B C_casc : ℝ} (hC : 0 < C_pre) (hCB : 0 < C_B) (hCc : 0 < C_casc) :
    0 ≤ cDriftC P C_pre C_B C_casc := by
  have := cPm_pos P
  have := cT_pos P
  have := cRow_pos P hC
  have := cKB_pos P hC
  have := cErr_nonneg (P := P) hC hCB hCc
  unfold cDriftC; positivity

open Classical in
/-- **Drift of the cascades** at one prestate: the averaged difference between the reversals and
their single slots. -/
theorem casc_drift_le {B_cap : ℕ} {C_pre C_8 C_cross C_B C_casc : ℝ} (hCB : 1 ≤ C_B)
    (hCB3 : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B) (hCc : 1 ≤ C_casc)
    {T : TileConfig P H s l} {st : TileExecState P H T} (hpre : PortPre T st C_pre)
    (hbr : BroadN T C_pre st) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1) (hlate : T.isLate = true)
    (hB_le : T.B_cap ≤ B_cap) {ι U : Type*} [Fintype ι] [Fintype U] (xf : ι → Torus3D H.L)
    (hinj : Function.Injective xf) (hx : ∀ i, xf i ∈ T.Q_0) (wt : ι → U → ℝ) (hwt : ∀ i u, 0 ≤ wt i u)
    (Rev E2 : ι → U → Prop)
    (hE1 : ∀ i, ∑ u, (if Rev i u then wt i u else 0) ≤ 2 * T.t / H.lam ^ 2)
    (hE2 : ∀ i, ∑ u, (if E2 i u then wt i u else 0) ≤
      8 * C_B * T.t ^ (-3 * Freedman.uPar) * (T.t / H.lam ^ 2) ^ 2)
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ C_casc * (H.lam / Real.sqrt T.t)) (D_xx : ι → ℝ)
    (hD : ∀ i, |tilePortP T st (bitPortOf T (xf i) (hx i)) ^ 2 / D_xx i| ≤ 2)
    (Dm : ι → U → Matrix (PortIdx T) (PortIdx T) ℂ)
    (hout : ∀ i u, Rev i u →
      CascOut T st (xf i) (hx i) C_pre C_8 C_cross C_B C_casc (c i) (E2 i u) (Dm i u)) :
    ‖∑ i, ∑ u, wt i u • (if Rev i u then Dm i u -
        rieszN T (singleSlotLWeight T st (bitPortOf T (xf i) (hx i)) (c i) (D_xx i)) else 0)‖ ≤
      cDriftC P C_pre C_B C_casc * T.t ^ Freedman.aStarPar := by
  have ht_pos := T.t_pos
  have hsq := Real.sqrt_pos.mpr ht_pos
  have hC_pos := hpre.hC_pos
  have hCB0 : 0 < C_B := by linarith
  have hCc0 : 0 < C_casc := by linarith
  have hB := hpre.portBd
  have hPm := cPm_pos P
  have hcT := cT_pos P
  have hR := cRow_pos P hC_pos
  have hKB := cKB_pos P hC_pos
  have hEr := cErr_nonneg (P := P) hC_pos hCB0 hCc0
  have hlt_lam : T.t ^ Freedman.aPar < H.lam := of_decide_eq_true hlate
  have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) hlt_lam
  have ht_lam := tile_isLate_t_div_lamSq hlate
  set F0 := TrialUpdates.entryF (tilePortT T st) with hF0
  have hF : ∀ i j, 0 ≤ F0 i j := fun _ _ => sq_nonneg _
  set sl : ι → PortIdx T → PortIdx T → ℝ :=
    fun i => singleSlotLWeight T st (bitPortOf T (xf i) (hx i)) (c i) (D_xx i) with hsl
  set m := T.t ^ (-3 * Freedman.uPar) with hm
  have hm1 : 1 ≤ m :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
  have hm0 : 0 < m := by linarith
  -- scales
  set y := T.t / H.lam ^ 2 with hy
  set r := Real.sqrt T.t / H.lam with hr
  have hy0 : 0 < y := by positivity
  have hr0 : 0 < r := by positivity
  have hry : r ^ 2 = y := by rw [hr, div_pow, Real.sq_sqrt ht_pos.le]
  have hr1 : r ≤ 1 := by
    have h1 : y ≤ 1 := ht_lam.2.trans (Real.rpow_le_one ht_pos.le ht1 (by
      unfold Freedman.aPar; norm_num))
    rw [← hry] at h1
    exact (sq_le_one_iff₀ hr0.le).mp h1
  have hyr : y ≤ r := by rw [← hry, sq]; exact mul_le_of_le_one_left hr0.le hr1
  have hly : H.lam / Real.sqrt T.t * y = r := by
    have h1 : y = r * r := by rw [← hry, sq]
    rw [h1, hr]; field_simp
  have hlly : H.lam ^ 2 / T.t * y = 1 := by rw [hy]; field_simp
  set Λ := H.lam / Real.sqrt T.t with hΛ
  have hΛ0 : 0 < Λ := by positivity
  set Λ2 := H.lam ^ 2 / T.t with hΛ2
  have hΛ20 : 0 < Λ2 := by positivity
  have hE1' : ∀ i, ∑ u, (if Rev i u then wt i u else 0) ≤ 2 * y := fun i =>
    (hE1 i).trans_eq (by rw [hy]; ring)
  -- average of a two-level bound
  have havg : ∀ i (α β : ℝ), 0 ≤ α → 0 ≤ β →
      ∑ u, wt i u * (if Rev i u then (if E2 i u then β else α) else 0) ≤
        α * (2 * y) + β * (8 * C_B * m * y ^ 2) := fun i α β hα hβ => by
    have h1 : ∀ u, wt i u * (if Rev i u then (if E2 i u then β else α) else 0) ≤
        α * (if Rev i u then wt i u else 0) + β * (if E2 i u then wt i u else 0) := fun u => by
      have a1 := mul_nonneg hα (hwt i u)
      have a2 := mul_nonneg hβ (hwt i u)
      split_ifs <;> linarith
    refine (Finset.sum_le_sum fun u _ => h1 u).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hE1' i) hα) (mul_le_mul_of_nonneg_left (hE2 i) hβ)
  -- data of the reversals
  have hdat : ∀ i u, ∃ (W : PortIdx T → PortIdx T → ℝ) (Δ : Matrix (PortIdx T) (PortIdx T) ℂ),
      Rev i u → Dm i u = rieszN T W ∧ (∀ a b, W b a = W a b) ∧
        (∀ q q', ‖Δ q q'‖ ≤ if q ∈ ballPorts T (xf i) ∧ q' ∈ ballPorts T (xf i) then
          (if E2 i u then 2 * (C_casc * Λ) else C_casc * (C_B * m)) else 0) ∧
        ∀ f : PortIdx T → ℂ, |∑ a, ∑ j, (W a j - sl i a j -
            linW (tilePortT T st) (tilePortP T st) Δ a j) * ‖f a - f j‖ ^ 2| ≤
          cErr P C_pre C_B C_casc * (m ^ 4 * (1 + if E2 i u then Λ2 else Λ)) *
            TrialUpdates.localEnergyB F0 (ballPorts T (xf i)) f := fun i u => by
    by_cases hrev : Rev i u
    · obtain ⟨W, Δ, h1, h2, h3, h4⟩ :=
        casc_slot_err hCB hCc hpre ht1 hlam_pos hlam1 (hx i) (hc i) (hD i) (hout i u hrev)
      exact ⟨W, Δ, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨fun _ _ => 0, 0, fun h => absurd h hrev⟩
  choose W Δ hWΔ using hdat
  let w1 : ι × U → ℝ := fun k => if Rev k.1 k.2 then wt k.1 k.2 else 0
  let wE : PortIdx T → PortIdx T → ℝ := fun a b => ∑ k : ι × U, w1 k * (W k.1 k.2 a b - sl k.1 a b)
  have hlhs : ∑ i, ∑ u, wt i u • (if Rev i u then Dm i u - rieszN T (sl i) else 0) = rieszN T wE := by
    have h1 : rieszN T wE = ∑ k : ι × U, rieszN T (fun a b => w1 k * (W k.1 k.2 a b - sl k.1 a b)) :=
      rieszN_sum T Finset.univ fun k a b => w1 k * (W k.1 k.2 a b - sl k.1 a b)
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
    rw [rieszN_smul, rieszN_sub]
    by_cases hrev : Rev i u
    · simp only [w1, ite_eq_left hrev]
      rw [(hWΔ i u hrev).1]
    · simp only [w1, ite_eq_right hrev, zero_smul, smul_zero]
  have hslsym : ∀ i a b, sl i b a = sl i a b := fun i a b => by
    rw [hsl]; dsimp only; rw [hpre.singleSlot_eq]; exact slotW_symm hB.sym _ _ _ a b
  have hsym : ∀ a b, wE b a = wE a b := fun a b => by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hrev : Rev k.1 k.2
    · rw [(hWΔ k.1 k.2 hrev).2.1 a b, hslsym]
    · simp only [w1, ite_eq_right hrev, zero_mul]
  -- averaged coefficient matrix
  set μ := C_casc * (C_B * m) * (2 * y) + 2 * (C_casc * Λ) * (8 * C_B * m * y ^ 2) with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hμle : μ ≤ 18 * C_casc * C_B * m * y := by
    have h1 : 2 * (C_casc * Λ) * (8 * C_B * m * y ^ 2) = 16 * C_casc * C_B * m * y * (Λ * y) := by ring
    have h2 : 16 * C_casc * C_B * m * y * r ≤ 16 * C_casc * C_B * m * y * 1 :=
      mul_le_mul_of_nonneg_left hr1 (by positivity)
    rw [hμ, h1, hly]; linarith
  let bi : ι → PortIdx T → ℝ := fun i q => if q ∈ ballPorts T (xf i) then 1 else 0
  have hbi : ∀ i q, 0 ≤ bi i q := fun i q => by dsimp only [bi]; split_ifs <;> norm_num
  let N : PortIdx T → PortIdx T → ℝ := fun q q' => ∑ i, μ * (bi i q * bi i q')
  let Mb : Matrix (PortIdx T) (PortIdx T) ℂ := fun q q' => ∑ k : ι × U, (w1 k : ℂ) * Δ k.1 k.2 q q'
  have hMN : ∀ q q', ‖Mb q q'‖ ≤ N q q' := fun q q' => by
    refine (norm_sum_le _ _).trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : ∀ u, ‖(w1 (i, u) : ℂ) * Δ i u q q'‖ ≤
        (wt i u * (if Rev i u then (if E2 i u then 2 * (C_casc * Λ) else C_casc * (C_B * m)) else 0)) *
          (bi i q * bi i q') := fun u => by
      by_cases hrev : Rev i u
      · have h2 := (hWΔ i u hrev).2.2.1 q q'
        have h3 : (if q ∈ ballPorts T (xf i) ∧ q' ∈ ballPorts T (xf i) then
            (if E2 i u then 2 * (C_casc * Λ) else C_casc * (C_B * m)) else 0) =
            (if E2 i u then 2 * (C_casc * Λ) else C_casc * (C_B * m)) * (bi i q * bi i q') := by
          by_cases h4 : q ∈ ballPorts T (xf i) <;> by_cases h5 : q' ∈ ballPorts T (xf i) <;>
            simp [bi, h4, h5]
        rw [h3] at h2
        simp only [w1, ite_eq_left hrev]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwt i u), mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (hwt i u)
      · simp [w1, hrev]
    refine (Finset.sum_le_sum fun u _ => h1 u).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (havg i _ _ (by positivity) (by positivity))
      (mul_nonneg (hbi i q) (hbi i q'))
  set n := ballN T with hn
  have hn1 : 1 ≤ n := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) (ballR T)]) (ballN_ge T)
  have hsumbi : ∀ i, ∑ q, bi i q ≤ 2 * n := fun i => by
    refine le_trans (le_of_eq ?_) (ballPorts_card_le T (xf i))
    simp [bi]
  have hNsym : ∀ q q', N q q' = N q' q := fun q q' =>
    Finset.sum_congr rfl fun i _ => by rw [mul_comm (bi i q)]
  have hcol : ∀ q', ∑ q, N q q' ≤ 2 * μ * n ^ 2 := fun q' => by
    have h1 : ∑ q, N q q' = μ * ∑ i, (∑ q, bi i q) * bi i q' := by
      simp only [N]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
    have h2 : ∑ i, bi i q' ≤ n := by
      have h3 := sum_ball_swap_le T xf hinj (fun p => if p = q' then (1 : ℝ) else 0)
        fun p => by split_ifs <;> norm_num
      simpa [bi] using h3
    rw [h1]
    have h4 : ∑ i, (∑ q, bi i q) * bi i q' ≤ 2 * n * ∑ i, bi i q' := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hsumbi i) (hbi i q')
    have h5 := mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hμ0
    linarith
  have hrow : ∀ q, ∑ q', N q q' ≤ 2 * μ * n ^ 2 := fun q => by
    rw [Finset.sum_congr rfl fun q' _ => hNsym q q']; exact hcol q
  have hnle : n ^ 4 ≤ C_B ^ 4 * m ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (ballN_le ht1 hB_le hCB3) 4
  -- powers
  have hrle : r ≤ T.t ^ (1 / 2 - Freedman.aPar) := by
    rw [hr, Real.rpow_sub ht_pos, Real.sqrt_eq_rpow]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg ht_pos.le _) (Real.rpow_pos_of_pos ht_pos _) hlt_lam.le
  have hs1 : m ^ 9 * r ≤ T.t ^ Freedman.aStarPar := by
    have h2 : m ^ 9 = T.t ^ (-27 * Freedman.uPar) := by
      rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; congr 1; push_cast; ring
    refine (mul_le_mul_of_nonneg_left hrle (by positivity)).trans ?_
    rw [h2, ← Real.rpow_add ht_pos]
    exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1
      (by unfold Freedman.aStarPar Freedman.sPar Freedman.aPar Freedman.uPar; norm_num)
  have hs2 : m ^ 5 * (y / Real.sqrt T.t) ≤ T.t ^ Freedman.aStarPar := by
    have h1 : y / Real.sqrt T.t ≤ T.t ^ (1 / 2 - 2 * Freedman.aPar) := by
      rw [show (1 / 2 - 2 * Freedman.aPar : ℝ) = (1 - 2 * Freedman.aPar) - 1 / 2 by ring,
        Real.rpow_sub ht_pos _ (1 / 2 : ℝ), ← Real.sqrt_eq_rpow]
      exact div_le_div_of_nonneg_right ht_lam.2 hsq.le
    have h2 : m ^ 5 = T.t ^ (-15 * Freedman.uPar) := by
      rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; congr 1; push_cast; ring
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [h2, ← Real.rpow_add ht_pos]
    exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1
      (by unfold Freedman.aStarPar Freedman.sPar Freedman.aPar Freedman.uPar; norm_num)
  rw [hlhs]
  refine rieszN_opNorm_le_of_form T hsym (mul_nonneg (cDriftC_nonneg hC_pos hCB0 hCc0)
    (Real.rpow_nonneg ht_pos.le _)) fun f v => ?_
  have hE0 : 0 ≤ tEnergy T f v := splitEnergy_nonneg (portSite T) (tb_pos T) f v
  set E := tEnergy T f v with hE
  set A := T.t ^ Freedman.aStarPar with hA
  have hA0 : 0 < A := Real.rpow_pos_of_pos ht_pos _
  set LB : ι → ℝ := fun i => TrialUpdates.localEnergyB F0 (ballPorts T (xf i)) f with hLB
  have hLB0 : ∀ i, 0 ≤ LB i := fun i => localEnergyB_nonneg hF _ f
  let Rm : ι × U → ℝ := fun k => ∑ a, ∑ b, (W k.1 k.2 a b - sl k.1 a b -
    linW (tilePortT T st) (tilePortP T st) (Δ k.1 k.2) a b) * ‖f a - f b‖ ^ 2
  have hsplit : ∑ a, ∑ b, wE a b * ‖f a - f b‖ ^ 2 =
      ∑ a, ∑ b, linW (tilePortT T st) (tilePortP T st) Mb a b * ‖f a - f b‖ ^ 2 +
        ∑ k, w1 k * Rm k := by
    have h1 : ∑ k, w1 k * Rm k = ∑ a, ∑ b, (∑ k, w1 k * (W k.1 k.2 a b - sl k.1 a b -
        linW (tilePortT T st) (tilePortP T st) (Δ k.1 k.2) a b)) * ‖f a - f b‖ ^ 2 := by
      simp only [Rm, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h2 : linW (tilePortT T st) (tilePortP T st) Mb a b =
        ∑ k, w1 k * linW (tilePortT T st) (tilePortP T st) (Δ k.1 k.2) a b :=
      linW_sum_smul (tilePortT T st) (tilePortP T st) w1 (fun k => Δ k.1 k.2) a b
    rw [h2, ← add_mul, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  -- main term
  have hτ : 0 < cT P / Real.sqrt T.t := div_pos hcT hsq
  have hmain : |∑ a, ∑ b, linW (tilePortT T st) (tilePortP T st) Mb a b * ‖f a - f b‖ ^ 2| ≤
      cPm P ^ 2 * cT P * (18 * C_casc * C_B) * C_B ^ 4 * (12 * cKB P C_pre + 288 * cRow P C_pre) *
        (A * E) := by
    have h1 := linForm_le hB hPm hτ hpre.op.2 hMN hcol hrow f
    have h2 : edgeSum (tilePortT T st) f ≤ cKB P C_pre * E := hpre.edge_sum hbr f v
    have h3 : ∑ q, ∑ q', N q q' * ‖f q - f q'‖ ^ 2 ≤ μ * (288 * n ^ 4 * E) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (sum_ball_diff_le T ht1 xf hinj f v) hμ0)
      simp only [N, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun q _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h4 : ∀ q, ∑ q', μ * (bi i q * bi i q') * ‖f q - f q'‖ ^ 2 =
          if q ∈ ballPorts T (xf i) then ∑ q' ∈ ballPorts T (xf i), μ * ‖f q - f q'‖ ^ 2 else 0 :=
        fun q => by
          by_cases hq : q ∈ ballPorts T (xf i)
          · rw [ite_eq_left hq]
            have h5 : ∀ q', μ * (bi i q * bi i q') * ‖f q - f q'‖ ^ 2 =
                if q' ∈ ballPorts T (xf i) then μ * ‖f q - f q'‖ ^ 2 else 0 := fun q' => by
              by_cases hq' : q' ∈ ballPorts T (xf i) <;> simp [bi, hq, hq']
            rw [Finset.sum_congr rfl fun q' _ => h5 q', Finset.sum_ite_mem, Finset.univ_inter]
          · rw [ite_eq_right hq]
            exact Finset.sum_eq_zero fun q' _ => by simp [bi, hq]
      rw [Finset.sum_congr rfl fun q _ => h4 q, Finset.sum_ite_mem, Finset.univ_inter]
    have h5 : 6 * (2 * μ * n ^ 2) * edgeSum (tilePortT T st) f +
        cRow P C_pre * ∑ q, ∑ q', N q q' * ‖f q - f q'‖ ^ 2 ≤
        μ * n ^ 4 * (12 * cKB P C_pre + 288 * cRow P C_pre) * E := by
      have a1 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 6 * (2 * μ * n ^ 2))
      have a2 := mul_le_mul_of_nonneg_left h3 hR.le
      have a3 : n ^ 2 ≤ n ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
      have a4 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ 12 * μ * (cKB P C_pre * E))
      linarith
    have h6 : cT P / Real.sqrt T.t * (μ * n ^ 4) ≤ cT P * (18 * C_casc * C_B) * C_B ^ 4 * A := by
      have a1 := mul_le_mul hμle hnle (by positivity) (by positivity)
      have a2 := mul_le_mul_of_nonneg_left a1 hτ.le
      refine a2.trans ?_
      calc _ = cT P * (18 * C_casc * C_B) * C_B ^ 4 * (m ^ 5 * (y / Real.sqrt T.t)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs2 (by positivity)
    refine h1.trans ?_
    have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ cPm P ^ 2 * (cT P / Real.sqrt T.t))
    refine h7.trans ?_
    have h8 := mul_le_mul_of_nonneg_left h6
      (by positivity : 0 ≤ cPm P ^ 2 * (12 * cKB P C_pre + 288 * cRow P C_pre) * E)
    linarith
  -- remaining terms
  have hrem : |∑ k, w1 k * Rm k| ≤
      20 * C_B * cErr P C_pre C_B C_casc * ((cKB P C_pre + 288) * C_B ^ 4) * (A * E) := by
    have h1 : ∀ i, ∑ u, |w1 (i, u) * Rm (i, u)| ≤
        cErr P C_pre C_B C_casc * m ^ 4 * (20 * C_B * m * r) * LB i := fun i => by
      have h2 : ∀ u, |w1 (i, u) * Rm (i, u)| ≤
          (wt i u * (if Rev i u then (if E2 i u then 1 + Λ2 else 1 + Λ) else 0)) *
            (cErr P C_pre C_B C_casc * m ^ 4 * LB i) := fun u => by
        by_cases hrev : Rev i u
        · have h3 := (hWΔ i u hrev).2.2.2 f
          simp only [w1, ite_eq_left hrev]
          rw [abs_mul, abs_of_nonneg (hwt i u), mul_assoc]
          refine mul_le_mul_of_nonneg_left (h3.trans_eq ?_) (hwt i u)
          split_ifs <;> ring
        · simp [w1, hrev]
      refine (Finset.sum_le_sum fun u _ => h2 u).trans ?_
      rw [← Finset.sum_mul]
      have h4 := havg i (1 + Λ) (1 + Λ2) (by positivity) (by positivity)
      have h5 : (1 + Λ) * (2 * y) + (1 + Λ2) * (8 * C_B * m * y ^ 2) ≤ 20 * C_B * m * r := by
        have a1 : (1 + Λ) * (2 * y) = 2 * y + 2 * (Λ * y) := by ring
        have a2 : (1 + Λ2) * (8 * C_B * m * y ^ 2) =
            8 * C_B * m * (y * y) + 8 * C_B * m * ((Λ2 * y) * y) := by ring
        have a3 : y * y ≤ r := (mul_le_of_le_one_left hy0.le (hyr.trans hr1)).trans hyr
        have a4 : 1 ≤ C_B * m := one_le_mul_of_one_le_of_one_le hCB hm1
        have a5 := mul_le_mul_of_nonneg_right a4 hr0.le
        have a6 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ 8 * C_B * m)
        have a7 := mul_le_mul_of_nonneg_left hyr (by positivity : 0 ≤ 8 * C_B * m)
        rw [a1, a2, hly, hlly, one_mul]
        linarith
      have h6 : 0 ≤ cErr P C_pre C_B C_casc * m ^ 4 * LB i :=
        mul_nonneg (by positivity) (hLB0 i)
      refine (mul_le_mul_of_nonneg_right (h4.trans h5) h6).trans_eq ?_
      ring
    have h2 : ∑ i, LB i ≤ (cKB P C_pre + 288) * n ^ 4 * E := sum_ball_energy_le hpre hbr ht1 xf hinj f v
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [← Finset.mul_sum]
    have h3 := mul_le_mul_of_nonneg_left hnle (by positivity : 0 ≤ (cKB P C_pre + 288) * E)
    have h4 : ∑ i, LB i ≤ (cKB P C_pre + 288) * E * (C_B ^ 4 * m ^ 4) := by linarith
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
    have h5 := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤
      20 * C_B * cErr P C_pre C_B C_casc * ((cKB P C_pre + 288) * C_B ^ 4) * E)
    refine le_trans (le_of_eq ?_) (h5.trans_eq ?_) <;> ring
  rw [hsplit, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1 := abs_add_le (∑ a, ∑ b, linW (tilePortT T st) (tilePortP T st) Mb a b * ‖f a - f b‖ ^ 2)
    (∑ k, w1 k * Rm k)
  have h2 : 0 ≤ cDriftC P C_pre C_B C_casc * (A * E) :=
    mul_nonneg (cDriftC_nonneg hC_pos hCB0 hCc0) (by positivity)
  have h3 : cDriftC P C_pre C_B C_casc * (A * E) =
      cPm P ^ 2 * cT P * (18 * C_casc * C_B) * C_B ^ 4 * (12 * cKB P C_pre + 288 * cRow P C_pre) *
        (A * E) + 20 * C_B * cErr P C_pre C_B C_casc * ((cKB P C_pre + 288) * C_B ^ 4) * (A * E) := by
    unfold cDriftC; ring
  linarith

end

end Anderson3D.GapALCasc
