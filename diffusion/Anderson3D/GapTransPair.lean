import Anderson3D.GapTransStep
import Anderson3D.TileScalarMoments

/-!
# Transfer stored → exact, 7: the paired step

`relD_step`: from agreement at an alarm-free prefix, one free step of both runs raises the alarm in both or
in neither; in the second case agreement persists and `StepP` records the common edit.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {X δ : ℝ}
  {B : Finset (Torus3D H.L)} {e0 h0 e h : TileExecState P H T}

lemma mem_act {st : TileExecState P H T} {i : Torus3D H.L} :
    i ∈ st.curSt.activeSet ↔ (st.curSt.site i).kind ≠ .terminal := by
  unfold GlobalStageState.activeSet; simp

lemma mem_pend {st : TileExecState P H T} {i : Torus3D H.L} :
    i ∈ st.curSt.pendingSet ↔ (st.curSt.site i).kind ≠ .terminal ∧ (st.curSt.site i).pending = true := by
  unfold GlobalStageState.pendingSet; simp

lemma t_le1 (T : TileConfig P H s l) : T.t ≤ 1 := T.t_le_one

lemma sgn_abs (b : Bool) : |Anderson3D.signVal b| = 1 := by cases b <;> simp [Anderson3D.signVal]

/-- Port masses agree at the sites of the box. -/
lemma RelD.mass2 (R : RelD T X δ B e0 h0 e h) {p : PortIdx T} (hp : portSite T p ∈ B) :
    tilePortMass2 T h p = tilePortMass2 T e p := by
  unfold tilePortMass2
  simp only [mem_act, R.kind _ hp, R.rem, R.mass _ hp]

section Ops
variable {c : ℕ} {x : Torus3D H.L} {rd rd' : Rds T}

/-- Auxiliary step. -/
theorem relD_aux (E : EntD T X δ B e0 h0) (R : RelD T X δ B e0 h0 e h) (hc : c < e.remSlots.length)
    (hx : e.remSlots[c] = x) (hk : (e.curSt.site x).kind ≠ .terminal)
    (ha : (e.curSt.site x).kind = .auxiliary ∨ T.allAux = true) (ξ : Bool) :
    RelD T X δ B e0 h0 (clearStop (opAux T e c x ξ rd)) (clearStop (opAux T h c x ξ rd')) := by
  have hxr : x ∈ e.remSlots := hx ▸ List.getElem_mem hc
  have hxs := R.remS x hxr
  have hxB := E.slotB hxs
  obtain ⟨f1, f2, f3, f4, f5, f6, _, _⟩ := R.fresh x hxr hk
  have hk0 : (e0.curSt.site x).kind ≠ .terminal := by rw [← f1]; exact hk
  have hnc : ¬ (e.curSt.site x).kind = .coupled := by
    rcases ha with ha | ha
    · rw [ha]; exact fun h => SiteKind.noConfusion h
    · rw [f1]; exact E.aux ha x hxs
  have hm : e.portMass x = 1 := by rw [f3]; exact E.slotMass x hxs hk0
  have I := E.ini x hxB hk0
  rw [← f1, ← f2, ← f3, ← f4, ← f5, hm, one_mul] at I
  have hX0 : 0 < X := by linarith [E.hX]
  have hℓ : 0 < (e.curSt.site x).ℓ := lt_of_lt_of_le (inv_pos.mpr hX0) (I.lB hnc)
  have hwt0 : 0 ≤ P.w * T.t := mul_nonneg P.hw_pos.le T.t_pos.le
  have hwt1 : P.w * T.t ≤ 1 := by nlinarith [P.hw_pos, P.hw_lt_quarter, T.t_pos, t_le1 T]
  have hsq : Real.sqrt (P.w * T.t) ≤ 1 := Real.sqrt_le_one.mpr hwt1
  have hsq0 := Real.sqrt_nonneg (P.w * T.t)
  have hb : |Anderson3D.signVal ξ * (e.curSt.site x).ℓ * Real.sqrt (P.w * T.t)| ≤ X := by
    rw [abs_mul, abs_mul, sgn_abs, one_mul, abs_of_pos hℓ, abs_of_nonneg hsq0]
    exact (mul_le_of_le_one_right hℓ.le hsq).trans (I.lB' hnc)
  have b := I.base E.hX E.hδ E.hs
  refine relD_single E R hc hx hk (se := (auxSlotUpdate P T.t (e.curSt.site x) ξ (e.fullG x x)).1)
    (sh := (auxSlotUpdate P T.t (h.curSt.site x) ξ (h.fullG x x)).1) (qe := e.sqrtA x) (qh := h.sqrtA x)
    (sg := e.savedSign x) (ye := dyAux T e x ξ) (yh := dyAux T h x ξ) ?_ ?_ rfl (R.kind x hxB) ?_ (R.ell x hxB)
    (R.pend x hxB) ?_ ?_ ?_ ?_
  · unfold sgl opAux
    congr 1
    · funext i; split_ifs with h' <;> [rw [h']; rfl]
    · funext i; split_ifs with h' <;> [rw [h']; rfl]
  · unfold sgl opAux
    congr 1
    · funext i; split_ifs with h' <;> [rw [h']; rfl]
    · funext i; split_ifs with h' <;> [rw [h', R.sign x hxB]; rfl]
  · change (h.curSt.site x).a + Anderson3D.signVal ξ * (h.curSt.site x).ℓ * _ = _
    rw [R.a x hxB, R.ell x hxB]; rfl
  · exact I.crd_aux E.hX E.hδ E.hs hnc hb (mul_nonneg P.hq0.le T.t_pos.le)
      (by nlinarith [P.hq0, P.hq_lt1, T.t_pos, t_le1 T])
  · unfold dyAux auxSlotUpdate
    dsimp only
    rw [R.ell x hxB]
    have hl : Nr X δ 1 ((e.curSt.site x).ℓ : ℂ) ((e.curSt.site x).ℓ : ℂ) :=
      nr_const E.hX E.hδ (by rw [abs_of_pos hℓ, pow_one]; exact (I.lB' hnc))
    have hl' : Nr X δ 1 (((e.curSt.site x).ℓ : ℂ))⁻¹ (((e.curSt.site x).ℓ : ℂ))⁻¹ := by
      have := nr_const E.hX E.hδ (a := (e.curSt.site x).ℓ⁻¹) (n := 1) (by
        rw [abs_of_pos (inv_pos.mpr hℓ), pow_one]; exact inv_le_of_inv_le₀ hX0 (I.lB hnc))
      push_cast at this; exact this
    have h1 : Nr X δ 6 ((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ)
        ((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) := nr_const E.hX E.hδ (by
      rw [abs_mul, sgn_abs, one_mul, abs_of_nonneg hsq0]; exact hsq.trans (one_le_pow_X E.hX 6))
    have h2 := ((nr_const E.hX E.hδ (a := P.w * T.t) (n := 0) (by
      rw [abs_of_nonneg hwt0, pow_zero]; exact hwt1)).mul E.hX E.hδ b.rN).mul E.hX E.hδ hl'
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact (hl.mul E.hX E.hδ (h1.add E.hX E.hδ (h2.mono E.hX E.hδ (by norm_num)))).mono E.hX E.hδ (by norm_num)
  · have h1 : 0 < X⁻¹ := inv_pos.mpr hX0
    have h2 := I.im
    exact ⟨by linarith [norm_nonneg (e.sqrtA x)], by
      change ‖(e.curSt.site x).rExact‖ ≤ _; linarith [norm_nonneg (e.curSt.site x).rExact], by
      change _ ≤ 4 * (e.curSt.site x).rExact.im; linarith⟩
  · rw [← physDiag_congr f1 f3, physDiag_live hk, hm]
    unfold dyAux auxSlotUpdate
    dsimp only
    have hℓc : ((e.curSt.site x).ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
    have hwq : (P.w : ℂ) = 1 - (P.q : ℂ) := by unfold ScaleParams.w; push_cast; ring
    push_cast
    rw [hwq]
    field_simp
    ring

lemma flip_small {k : Prop} [Decidable k] {a ℓ τ Δ : ℝ} {re rh qe qh : ℂ}
    (I : SiteIni X δ k a ℓ τ re rh qe qh) (hX0 : 0 < X) (hΔ : |Δ| * ‖re‖ ≤ 1 / 2) :
    ‖qe / (1 - (Δ : ℂ) * re)‖ ≤ 2 * ‖qe‖ ∧ ‖re / (1 - (Δ : ℂ) * re)‖ ≤ 2 * ‖re‖ ∧
      re.im ≤ 4 * (re / (1 - (Δ : ℂ) * re)).im := by
  have h5 : ‖(Δ : ℂ) * re‖ ≤ 1 / 2 := by rw [norm_mul, Complex.norm_real]; exact hΔ
  have h6 := norm_sub_norm_le (1 : ℂ) ((Δ : ℂ) * re)
  have h7 := norm_sub_le (1 : ℂ) ((Δ : ℂ) * re)
  rw [norm_one] at h6 h7
  have hD : 1 / 2 ≤ ‖1 - (Δ : ℂ) * re‖ := by linarith
  have hD2 : ‖1 - (Δ : ℂ) * re‖ ≤ 2 := by linarith
  have hi : 0 < re.im := lt_of_lt_of_le (inv_pos.mpr hX0) I.im
  have e : (re / (1 - (Δ : ℂ) * re)).im = re.im / ‖1 - (Δ : ℂ) * re‖ ^ 2 := by
    rw [Complex.div_im, ← sub_div, Complex.normSq_eq_norm_sq]
    congr 1
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_div, div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg qe]
  · rw [norm_div, div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg re]
  · rw [e, mul_div_assoc', le_div_iff₀ (by positivity)]
    have : ‖1 - (Δ : ℂ) * re‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD2 2
    nlinarith

/-- Coupled flip. -/
theorem relD_flip (E : EntD T X δ B e0 h0) (R : RelD T X δ B e0 h0 e h) (hc : c < e.remSlots.length)
    (hx : e.remSlots[c] = x) (hk : (e.curSt.site x).kind = .coupled) (f : Bool)
    (hl : ¬ (T.isLate = true ∧ 1 ≤ s ∧ f = true)) :
    RelD T X δ B e0 h0 (clearStop (opFlip T e c x f rd)) (clearStop (opFlip T h c x f rd')) := by
  have hxr : x ∈ e.remSlots := hx ▸ List.getElem_mem hc
  have hxs := R.remS x hxr
  have hxB := E.slotB hxs
  have hkt : (e.curSt.site x).kind ≠ .terminal := by rw [hk]; exact fun h => SiteKind.noConfusion h
  obtain ⟨f1, f2, f3, f4, f5, f6, _, _⟩ := R.fresh x hxr hkt
  have hk0 : (e0.curSt.site x).kind ≠ .terminal := by rw [← f1]; exact hkt
  have hm : e.portMass x = 1 := by rw [f3]; exact E.slotMass x hxs hk0
  have I := E.ini x hxB hk0
  rw [← f1, ← f2, ← f3, ← f4, ← f5, hm, one_mul] at I
  have hX0 : 0 < X := by linarith [E.hX]
  have hcl := E.slotClock x hxs (by rw [← f1]; exact hk)
  have hfl := E.flip x hxs (by rw [← f1]; exact hk) f hl
  rw [← f1, ← f6] at hfl
  rw [← f1] at hcl
  set a := (e.curSt.site x).a with ha
  set Δ := dlt (e.curSt.site x) P H s (e.savedSign x) f with hΔ
  have hΔh : dlt (h.curSt.site x) P H s (h.savedSign x) f = Δ := by
    unfold dlt; rw [R.a x hxB, R.sign x hxB]; rfl
  have haΔ : a + Δ = Anderson3D.signVal (xor (e.savedSign x) f) * Replay.reportMag P.σ P.q H.m (s + 1) := by
    rw [hΔ]; unfold dlt; ring
  have hrep : |a + Δ| ≤ 1 := by
    rw [haΔ, abs_mul, sgn_abs, one_mul, abs_of_nonneg (Replay.reportMag_nonneg _ _ _ _)]
    exact (reportMag_le_lam H _).trans (lam_le_one H)
  have hΔ2 : |Δ| ≤ X ^ 2 := by
    have h1 : |Δ| ≤ |a + Δ| + |a| := by
      calc |Δ| = |(a + Δ) - a| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have h2 := I.aB
    nlinarith [E.hX]
  have hclock : P.q * T.t = Replay.clockM P.σ P.q H.m (s + 1) := by
    unfold TileConfig.t HorizonConfig.clock Replay.clockM; rw [pow_succ]; ring
  have ha' : (a + Δ) ^ 2 + P.q * T.t = H.lam ^ 2 := by
    rw [haΔ, hclock, H.lam_sq]
    exact Replay.reportVal_sq_add_clockM P.hq0 P.hq_lt1 H.hm_pos (s + 1)
      (by cases xor (e.savedSign x) f <;> simp [Anderson3D.signVal])
  have hcl' : a ^ 2 + T.t = H.lam ^ 2 := by rw [H.lam_sq]; exact hcl
  have hC := I.crd_flip E.hX E.hδ E.hs hk P.hwq P.hq0.le hcl' ha' hΔ2 hfl
    (hrep.trans (one_le_pow_X E.hX 3)) P.hq_lt1.le
  have hdy : ∀ (st : TileExecState P H T), dyFlip T st x f = Replay.A_coupled (st.curSt.site x).a T.t (st.curSt.site x).rExact *
      (dlt (st.curSt.site x) P H s (st.savedSign x) f : ℂ) /
        (1 - (dlt (st.curSt.site x) P H s (st.savedSign x) f : ℂ) * (st.curSt.site x).rExact) := fun _ => rfl
  refine relD_single E R hc hx hkt (se := (coupledSlotUpdate P H s (e.curSt.site x) (e.savedSign x) f).1)
    (sh := (coupledSlotUpdate P H s (h.curSt.site x) (h.savedSign x) f).1)
    (qe := e.sqrtA x / (1 - (Δ : ℂ) * (e.curSt.site x).rExact))
    (qh := h.sqrtA x / (1 - (Δ : ℂ) * (h.curSt.site x).rExact))
    (sg := xor (e.savedSign x) f) (ye := dyFlip T e x f) (yh := dyFlip T h x f) rfl ?_ rfl (R.kind x hxB) ?_
    (R.ell x hxB) (R.pend x hxB) ?_ ?_ ?_ ?_
  · unfold sgl opFlip
    rw [hΔh, R.sign x hxB]
  · change Anderson3D.signVal (xor (h.savedSign x) f) * _ = Anderson3D.signVal (xor (e.savedSign x) f) * _
    rw [R.sign x hxB]
  · have e1 : (coupledSlotUpdate P H s (e.curSt.site x) (e.savedSign x) f).1.a = a + Δ := haΔ.symm
    have e2 : (coupledSlotUpdate P H s (h.curSt.site x) (h.savedSign x) f).1.rExact =
        (h.curSt.site x).rExact / (1 - (Δ : ℂ) * (h.curSt.site x).rExact) := by rw [← hΔh]; rfl
    rw [e1, e2]; exact hC
  · have h3 := I.dy_flip E.hX E.hδ E.hs hΔ2 hfl
    unfold sA at h3
    rw [ite_eq_left hk, ite_eq_left hk] at h3
    rw [hdy, hdy, hΔh, R.a x hxB]; exact h3
  · have e2 : (coupledSlotUpdate P H s (e.curSt.site x) (e.savedSign x) f).1.rExact =
        (e.curSt.site x).rExact / (1 - (Δ : ℂ) * (e.curSt.site x).rExact) := rfl
    rw [e2]; exact flip_small I hX0 hfl
  · rw [← physDiag_congr f1 f3, physDiag_live hkt, hm, one_mul]
    have hd := (flip_den E.hX E.hδ E.hs I hΔ2 hfl).2.1
    have hne : 1 - (Δ : ℂ) * (e.curSt.site x).rExact ≠ 0 := norm_pos_iff.mp (by linarith)
    have := (TrialUpdates.coupled_slot_scalar_identities a T.t P.w P.q H.lam Δ (e.curSt.site x).rExact 0
      P.hwq hcl' ha' hne).2.2.1
    have e1 : (coupledSlotUpdate P H s (e.curSt.site x) (e.savedSign x) f).1.a = a + Δ := haΔ.symm
    have e2 : (coupledSlotUpdate P H s (e.curSt.site x) (e.savedSign x) f).1.rExact =
        (e.curSt.site x).rExact / (1 - (Δ : ℂ) * (e.curSt.site x).rExact) := rfl
    rw [e1, e2, hdy]
    rw [← ha, ← hΔ, ← this]; ring

/-- Late cascade. -/
theorem relD_casc (E : EntD T X δ B e0 h0) (R : RelD T X δ B e0 h0 e h) (hc : c < e.remSlots.length)
    {Z mk : Finset (Torus3D H.L)} {fe fh : Torus3D H.L → Bool}
    (hZ : ∀ z ∈ Z, z ∈ B ∧ (e.curSt.site z).kind ≠ .terminal ∧ z ∈ casR T ∧ fh z = fe z) :
    RelD T X δ B e0 h0 (clearStop (opCasc T e c Z mk fe rd)) (clearStop (opCasc T h c Z mk fh rd')) := by
  have hsub : ∀ v, v ∈ e.remSlots.eraseIdx c → v ∈ e.remSlots := fun v hv => (List.eraseIdx_sublist _ _).subset hv
  have hdy : ∀ z ∈ Z, Nr X δ 24 (dyCasc T e Z fe z) (dyCasc T h Z fh z) := by
    intro z hz
    obtain ⟨hzB, hzk, _, hzf⟩ := hZ z hz
    unfold dyCasc
    rw [ite_eq_left hz, ite_eq_left hz, hzf, physDiag_live hzk, physDiag_live (by rw [R.kind z hzB]; exact hzk),
      R.a z hzB, R.mass z hzB]
    have h1 := (R.crd z hzB hzk).diag E.hX E.hδ
    have h2 : Nr X δ 17 ((P.σ * Anderson3D.signVal (fe z) : ℝ) : ℂ) ((P.σ * Anderson3D.signVal (fe z) : ℝ) : ℂ) :=
      nr_const E.hX E.hδ (by
        rw [abs_mul, sgn_abs, mul_one, abs_of_pos P.hσ0]
        exact ((sigma_le_lam H).trans (lam_le_one H)).trans (one_le_pow_X E.hX 17))
    exact (h2.sub E.hX E.hδ h1).mono E.hX E.hδ (by norm_num)
  have hz0 : ∀ (st : TileExecState P H T) f, ∀ i, i ∉ Z → dyCasc T st Z f i = 0 := fun st f i hi => by
    unfold dyCasc; exact ite_eq_right hi
  constructor
  case idx => exact congrArg (· + 1) R.idx
  case rem => exact congrArg (·.eraseIdx c) R.rem
  case len =>
    have := R.len
    change (e.remSlots.eraseIdx c).length + (e.stepIdx + 1) = _
    rw [List.length_eraseIdx_of_lt hc]; omega
  case nod => exact R.nod.sublist (List.eraseIdx_sublist _ _)
  case remS => exact fun v hv => R.remS v (hsub v hv)
  case ed => exact congrArg (· ∪ Z) R.ed
  case mrk => exact congrArg (· ∪ mk) R.mrk
  case al => exact congrArg (fun m => checkSpatialAlarm T (m ∪ mk)) R.mrk
  case stE => rfl
  case stH => rfl
  case eE => exact R.eE
  case off =>
    intro i hi
    have hne : i ∉ Z := fun h' => hi (hZ i h').1
    change (if i ∈ Z then _ else h.curSt.site i : SiteData).kind = _
    rw [ite_eq_right hne]; exact R.off i hi
  case offE =>
    intro i hi
    have hne : i ∉ Z := fun h' => hi (hZ i h').1
    change (if i ∈ Z then _ else e.curSt.site i : SiteData) = _ ∧ (if i ∈ Z then 0 else e.portMass i) = _ ∧
      e.sqrtA i = _
    rw [ite_eq_right hne, ite_eq_right hne]; exact R.offE i hi
  case kind =>
    intro i hi
    change (if i ∈ Z then _ else h.curSt.site i : SiteData).kind = (if i ∈ Z then _ else e.curSt.site i : SiteData).kind
    split_ifs
    · rfl
    · exact R.kind i hi
  case a =>
    intro i hi
    change (if i ∈ Z then _ else h.curSt.site i : SiteData).a = (if i ∈ Z then _ else e.curSt.site i : SiteData).a
    split_ifs with hz
    · change P.σ * Anderson3D.signVal (fh i) = P.σ * Anderson3D.signVal (fe i); rw [(hZ i hz).2.2.2]
    · exact R.a i hi
  case ell =>
    intro i hi
    change (if i ∈ Z then _ else h.curSt.site i : SiteData).ℓ = (if i ∈ Z then _ else e.curSt.site i : SiteData).ℓ
    split_ifs <;> exact R.ell i hi
  case pend =>
    intro i hi
    change (if i ∈ Z then _ else h.curSt.site i : SiteData).pending =
      (if i ∈ Z then _ else e.curSt.site i : SiteData).pending
    split_ifs <;> exact R.pend i hi
  case mass =>
    intro i hi
    change (if i ∈ Z then 0 else h.portMass i) = (if i ∈ Z then 0 else e.portMass i)
    split_ifs
    · rfl
    · exact R.mass i hi
  case sign => exact R.sign
  case kind0 =>
    intro i
    change (if i ∈ Z then _ else e.curSt.site i : SiteData).kind = _ ∨
      (if i ∈ Z then _ else e.curSt.site i : SiteData).kind = _
    split_ifs with hi
    · exact Or.inr rfl
    · exact R.kind0 i
  case fresh =>
    intro i hi hki
    by_cases hz : i ∈ Z
    · exact absurd (show (if i ∈ Z then _ else e.curSt.site i : SiteData).kind = .terminal by rw [ite_eq_left hz]) hki
    have hki' : (if i ∈ Z then _ else e.curSt.site i : SiteData).kind ≠ .terminal := hki
    rw [ite_eq_right hz] at hki'
    have := R.fresh i (hsub i hi) hki'
    change (if i ∈ Z then _ else e.curSt.site i : SiteData) = _ ∧ (if i ∈ Z then _ else h.curSt.site i : SiteData) = _ ∧
      (if i ∈ Z then 0 else e.portMass i) = _ ∧ e.sqrtA i = _ ∧ h.sqrtA i = _ ∧ e.savedSign i = _ ∧
      e.cumDiagShift i + dyCasc T e Z fe i = 0 ∧ h.cumDiagShift i + dyCasc T h Z fh i = 0
    rw [hz0 e fe i hz, hz0 h fh i hz, add_zero, add_zero, ite_eq_right hz, ite_eq_right hz, ite_eq_right hz]
    exact this
  case crd =>
    intro i hi hki
    by_cases hz : i ∈ Z
    · exact absurd (show (if i ∈ Z then _ else e.curSt.site i : SiteData).kind = .terminal by rw [ite_eq_left hz]) hki
    have hki' : (if i ∈ Z then _ else e.curSt.site i : SiteData).kind ≠ .terminal := hki
    rw [ite_eq_right hz] at hki'
    have := R.crd i hi hki'
    have s1 : (opCasc T e c Z mk fe rd).curSt.site i = e.curSt.site i := ite_eq_right hz
    have s2 : (opCasc T h c Z mk fh rd').curSt.site i = h.curSt.site i := ite_eq_right hz
    have s3 : (opCasc T e c Z mk fe rd).portMass i = e.portMass i := ite_eq_right hz
    change Crd X δ (((opCasc T e c Z mk fe rd).curSt.site i).kind = .coupled) ((opCasc T e c Z mk fe rd).curSt.site i).a
      ((opCasc T e c Z mk fe rd).curSt.site i).ℓ ((opCasc T e c Z mk fe rd).portMass i * T.t)
      ((opCasc T e c Z mk fe rd).curSt.site i).rExact ((opCasc T h c Z mk fh rd').curSt.site i).rExact
      (e.sqrtA i) (h.sqrtA i)
    rw [s1, s2, s3]; exact this
  case massP =>
    intro i hki
    by_cases hz : i ∈ Z
    · exact absurd (show (if i ∈ Z then _ else e.curSt.site i : SiteData).kind = .terminal by rw [ite_eq_left hz]) hki
    have hki' : (if i ∈ Z then _ else e.curSt.site i : SiteData).kind ≠ .terminal := hki
    rw [ite_eq_right hz] at hki'
    change (if i ∈ Z then 0 else e.portMass i) = _ ∨ (if i ∈ Z then 0 else e.portMass i) = _
    rw [ite_eq_right hz]; exact R.massP i hki'
  case cumN =>
    intro i
    change Nr X δ 26 (e.cumDiagShift i + dyCasc T e Z fe i) (h.cumDiagShift i + dyCasc T h Z fh i)
    by_cases hz : i ∈ Z
    · exact ((R.cumL i (hZ i hz).2.1).add E.hX E.hδ (hdy i hz)).mono E.hX E.hδ (by norm_num)
    · rw [hz0 e fe i hz, hz0 h fh i hz, add_zero, add_zero]; exact R.cumN i
  case cumL =>
    intro i hki
    by_cases hz : i ∈ Z
    · exact absurd (show (if i ∈ Z then _ else e.curSt.site i : SiteData).kind = .terminal by rw [ite_eq_left hz]) hki
    have hki' : (if i ∈ Z then _ else e.curSt.site i : SiteData).kind ≠ .terminal := hki
    rw [ite_eq_right hz] at hki'
    change Nr X δ 24 (e.cumDiagShift i + dyCasc T e Z fe i) (h.cumDiagShift i + dyCasc T h Z fh i)
    rw [hz0 e fe i hz, hz0 h fh i hz, add_zero, add_zero]; exact R.cumL i hki'
  case cumS =>
    intro i hi
    have hi' : i ∉ e.editedSet ∪ Z := hi
    rw [Finset.notMem_union] at hi'
    change e.cumDiagShift i + dyCasc T e Z fe i = 0 ∧ h.cumDiagShift i + dyCasc T h Z fh i = 0
    rw [hz0 e fe i hi'.2, hz0 h fh i hi'.2, add_zero, add_zero]; exact R.cumS i hi'.1
  case edS =>
    intro i hi
    rcases Finset.mem_union.mp (show i ∈ e.editedSet ∪ Z from hi) with h' | h'
    · exact R.edS i h'
    · obtain ⟨g1, g2, g3, _⟩ := hZ i h'
      exact ⟨g1, fun h0' => (R.kind0 i).elim (fun h1 => g2 (h1.trans h0')) g2, g3⟩
  case sm =>
    intro i hi hki
    by_cases hz : i ∈ Z
    · exact absurd (show (if i ∈ Z then _ else e.curSt.site i : SiteData).kind = .terminal by rw [ite_eq_left hz]) hki
    have hki' : (if i ∈ Z then _ else e.curSt.site i : SiteData).kind ≠ .terminal := hki
    rw [ite_eq_right hz] at hki'
    have s1 : (opCasc T e c Z mk fe rd).curSt.site i = e.curSt.site i := ite_eq_right hz
    change ‖e.sqrtA i‖ ≤ _ ∧ ‖((opCasc T e c Z mk fe rd).curSt.site i).rExact‖ ≤ _ ∧
      _ ≤ 4 * ((opCasc T e c Z mk fe rd).curSt.site i).rExact.im
    rw [s1]; exact R.sm i hi hki'
  case diag =>
    intro i
    change _ = _ + (e.cumDiagShift i + dyCasc T e Z fe i)
    by_cases hz : i ∈ Z
    · rw [physDiag_term (show (if i ∈ Z then _ else e.curSt.site i : SiteData).kind = .terminal by
        rw [ite_eq_left hz])]
      have s1 : ((opCasc T e c Z mk fe rd).curSt.site i).a = P.σ * Anderson3D.signVal (fe i) :=
        congrArg SiteData.a (ite_eq_left hz)
      change ((((opCasc T e c Z mk fe rd).curSt.site i).a : ℝ) : ℂ) = _
      rw [s1, ← add_assoc, ← R.diag i]
      unfold dyCasc
      rw [ite_eq_left hz]; ring
    · rw [hz0 e fe i hz, add_zero, ← R.diag i]
      exact physDiag_congr (ite_eq_right hz) (ite_eq_right hz)

end Ops

end

end Anderson3D.GapTrans
