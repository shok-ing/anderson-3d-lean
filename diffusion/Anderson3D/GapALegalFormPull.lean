import Anderson3D.GapALegalFormBox

/-!
# Part A, O1: the global energy weights on the box are the weights of the tile

* `boxPull_of_exec`: `BoxPull` for a consistent state of the trial.
* `boxF_split_le`: the `ℓ²` part of the tile energy of `boxF` plus the variance over the fibres is at
  most the `ℓ²` part of the global splitting on the box.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec
open AndersonTools TrialUpdates

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {A₀ : Finset (Torus3D H.L)}

/-! ### Fibres -/

lemma port_cases (a : PortIdx T) : ∃ x, ∃ hx : x ∈ T.Q_0, a = resPortOf T x hx ∨ a = bitPortOf T x hx := by
  refine ⟨portSite T a, portSite_mem_Q0 T a, ?_⟩
  cases hb : portIsBit T a with
  | false => exact Or.inl (portIdx_eq_of_site_bit T (by simp) (by simp [hb]))
  | true => exact Or.inr (portIdx_eq_of_site_bit T (by simp) (by simp [hb]))

lemma boxG_nn (e : Torus3D H.L → ℝ) (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) : 0 ≤ boxG T e p := by
  unfold boxG; split_ifs
  · exact sq_nonneg _
  · exact le_rfl

lemma boxG_le (e : Torus3D H.L → ℝ) (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) : boxG T e p ≤ 1 := by
  unfold boxG
  split_ifs
  · exact pow_le_one₀ (norm_nonneg _) (liftGam_le e p)
  · exact zero_le_one

lemma boxL_eq (a0 : PortIdx T) {p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}} (h : portSiteOf p ∈ T.Q_0) :
    boxL T a0 p = liftPort T p h := dite_eq_left h

lemma boxL_site (a0 : PortIdx T) {p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}} (h : portSiteOf p ∈ T.Q_0) :
    portSite T (boxL T a0 p) = portSiteOf p := by rw [boxL_eq a0 h, portSite_liftPort]

/-- Term of a fibre sum. -/
lemma fib_term (e : Torus3D H.L → ℝ) (a0 a : PortIdx T) {p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}}
    (h : portSiteOf p ≠ portSite T a) : (if boxL T a0 p = a then boxG T e p else 0) = 0 := by
  by_cases hQ : portSiteOf p ∈ T.Q_0
  · exact ite_eq_right fun h1 => h (by rw [← h1, boxL_site a0 hQ])
  · unfold boxG; rw [ite_eq_right hQ, ite_self]

lemma res_ne_bit {x y : Torus3D H.L} (hx : x ∈ T.Q_0) (hy : y ∈ T.Q_0) :
    resPortOf T x hx ≠ bitPortOf T y hy := fun h => by
  have := congrArg (portIsBit T) h
  simp at this

/-- A fibre has weight one, or zero. -/
lemma fibSum_box (e : Torus3D H.L → ℝ) (a0 a : PortIdx T) :
    fibSum (boxL (A₀ := A₀) T a0) (boxG T e) a =
      if portSite T a ∈ A₀ ∧ (portSite T a ∈ T.slotList ∨ portIsBit T a = false) then 1 else 0 := by
  unfold fibSum
  by_cases hA : portSite T a ∈ A₀
  swap
  · rw [ite_eq_right fun h => hA h.1]
    refine Finset.sum_eq_zero fun p _ => fib_term e a0 a fun h => hA ?_
    rw [← h]; rcases p with i | i <;> exact i.2
  have e3 : ∑ i : {i // i ∈ A₀}, (if boxL T a0 (Sum.inl i) = a then boxG T e (Sum.inl i) else 0) =
      if boxL T a0 (Sum.inl ⟨portSite T a, hA⟩) = a then boxG T e (Sum.inl ⟨portSite T a, hA⟩) else 0 :=
    Finset.sum_eq_single _ (fun i _ hi => fib_term e a0 a (p := Sum.inl i) fun h => hi (Subtype.ext h))
      (by simp)
  have e4 : ∑ i : {i // i ∈ A₀}, (if boxL T a0 (Sum.inr i) = a then boxG T e (Sum.inr i) else 0) =
      if boxL T a0 (Sum.inr ⟨portSite T a, hA⟩) = a then boxG T e (Sum.inr ⟨portSite T a, hA⟩) else 0 :=
    Finset.sum_eq_single _ (fun i _ hi => fib_term e a0 a (p := Sum.inr i) fun h => hi (Subtype.ext h))
      (by simp)
  rw [Fintype.sum_sum_type, e3, e4]
  obtain ⟨x, hx, ha⟩ := port_cases a
  have hs : x = portSite T a := by rcases ha with rfl | rfl <;> simp
  subst hs
  have hl : portSiteOf (Sum.inl ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ∈ T.Q_0 := hx
  have hr : portSiteOf (Sum.inr ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ∈ T.Q_0 := hx
  rw [boxL_eq a0 hl, boxL_eq a0 hr]
  have hB : isBitP (Sum.inl ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) := trivial
  have hB' : ¬ isBitP (Sum.inr ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) := fun h => h
  have e2 : liftPort T (Sum.inr ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) hr =
    resPortOf T _ hx := ite_eq_right fun h' => hB' h'.2
  have g1 : boxG T e (Sum.inl ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) =
    ‖liftGam T e (Sum.inl ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀})‖ ^ 2 := ite_eq_left hl
  have g2 : boxG T e (Sum.inr ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) =
    ‖liftGam T e (Sum.inr ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀})‖ ^ 2 := ite_eq_left hr
  rw [e2, g1, g2]
  by_cases hs : portSite T a ∈ T.slotList
  · have e1 : liftPort T (Sum.inl ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) hl =
      bitPortOf T _ hx := ite_eq_left ⟨hs, hB⟩
    have l1 : liftGam T e (Sum.inl ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) = 1 := ite_eq_left hs
    have l2 : liftGam T e (Sum.inr ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) = 1 := ite_eq_left hs
    rw [e1, l1, l2, ite_eq_left (show _ ∧ _ from ⟨hA, Or.inl hs⟩), norm_one, one_pow]
    rcases ha with ha | ha
    · rw [ite_eq_right (fun h => res_ne_bit hx hx (ha.symm.trans h.symm)), ite_eq_left ha.symm, zero_add]
    · rw [ite_eq_left ha.symm, ite_eq_right (fun h => res_ne_bit hx hx (h.trans ha)), add_zero]
  · have e1 : liftPort T (Sum.inl ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) hl =
      resPortOf T _ hx := ite_eq_right fun h' => hs h'.1
    rw [e1]
    rcases ha with ha | ha
    · have hb : portIsBit T a = false := (congrArg (portIsBit T) ha).trans (portIsBit_resPortOf T _ hx)
      rw [ite_eq_left ha.symm, ite_eq_left ha.symm, ite_eq_left (show _ ∧ _ from ⟨hA, Or.inr hb⟩)]
      unfold liftGam
      rw [ite_eq_right (show ¬ portSiteOf (Sum.inl ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ∈ T.slotList from hs),
        ite_eq_right (show ¬ portSiteOf (Sum.inr ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ∈ T.slotList from hs)]
      by_cases he : e (portSite T a) = 1
      · rw [ite_eq_left (show e (portSiteOf (Sum.inl ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀})) = 1 from he),
          ite_eq_left (show e (portSiteOf (Sum.inr ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀})) = 1 from he)]
        unfold rootMu
        rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (portMu_nn P.hw_pos.le P.hq0.le _),
          Real.sq_sqrt (portMu_nn P.hw_pos.le P.hq0.le _)]
        exact P.hwq
      · rw [ite_eq_right (show ¬ e (portSiteOf (Sum.inl ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀})) = 1 from he),
          ite_eq_right (show ¬ e (portSiteOf (Sum.inr ⟨portSite T a, hA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀})) = 1 from he), ite_eq_left hB, ite_eq_right hB']
        simp
    · have hb : portIsBit T a = true := (congrArg (portIsBit T) ha).trans (portIsBit_bitPortOf T _ hx)
      rw [ite_eq_right (fun h => res_ne_bit hx hx (h.trans ha)),
        ite_eq_right (fun h => res_ne_bit hx hx (h.trans ha)), add_zero, ite_eq_right]
      rintro ⟨-, h | h⟩
      · exact hs h
      · rw [hb] at h; exact Bool.noConfusion h

/-! ### Step 1a -/

lemma mass2_bit_zero {e : Torus3D H.L → ℝ} {st : TileExecState P H T} (hI : SlotInv T e st)
    {a : PortIdx T} (hs : portSite T a ∉ T.slotList) (hb : portIsBit T a = true) :
    tilePortMass2 T st a = 0 := by
  unfold tilePortMass2; dsimp only
  by_cases h1 : portSite T a ∈ st.curSt.activeSet
  · rw [ite_eq_right (not_not.2 h1), ite_eq_right (hI.other _ hs h1).1, ite_eq_left hb]
  · rw [ite_eq_left h1]

lemma mass2_off {st : TileExecState P H T} {a : PortIdx T} (h : portSite T a ∉ st.curSt.activeSet) :
    tilePortMass2 T st a = 0 := by
  unfold tilePortMass2; dsimp only; rw [ite_eq_left h]

/-- Tile weights through the site kernel. -/
lemma portW_exec_site {st : TileExecState P H T} (h : ExecOK T st) (hm : ∀ a, 0 ≤ tilePortMass2 T st a)
    (a b : PortIdx T) :
    GapAPre.portW T st a b = tilePortMass2 T st a * tilePortMass2 T st b *
      (massP (ofExec T st) (portSite T a) * massP (ofExec T st) (portSite T b) *
        ‖siteK (ofExec T st) (portSite T a) (portSite T b)‖) := by
  by_cases hab : portSite T a ∈ st.curSt.activeSet ∧ portSite T b ∈ st.curSt.activeSet
  swap
  · rcases not_and_or.1 hab with h1 | h1
    · rw [mass2_off h1, GapAPre.portW_zero (Or.inl (mass2_off h1))]; ring
    · rw [mass2_off h1, GapAPre.portW_zero (Or.inr (mass2_off h1))]; ring
  have hP : ∀ a, portSite T a ∈ st.curSt.activeSet →
      tilePortP T st a = Real.sqrt (tilePortMass2 T st a) * massP (ofExec T st) (portSite T a) :=
    fun a ha => by
      unfold tilePortP TrialUpdates.portP massP
      rw [ofExec_A ha]; rfl
  have hF : TrialUpdates.entryF (tilePortT T st) a b =
      Real.sqrt (tilePortMass2 T st a) * Real.sqrt (tilePortMass2 T st b) *
        ‖siteK (ofExec T st) (portSite T a) (portSite T b)‖ := by
    unfold TrialUpdates.entryF
    rw [← norm_pow]
    have h1 := entryK_site h a b
    unfold entryK at h1
    rw [h1, norm_mul, norm_mul]
    unfold tileRoot
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  unfold GapAPre.portW
  rw [hP a hab.1, hP b hab.2, hF]
  have ha := Real.mul_self_sqrt (hm a)
  have hb := Real.mul_self_sqrt (hm b)
  linear_combination (Real.sqrt (tilePortMass2 T st b) * Real.sqrt (tilePortMass2 T st b) *
    (massP (ofExec T st) (portSite T a) * massP (ofExec T st) (portSite T b) *
        ‖siteK (ofExec T st) (portSite T a) (portSite T b)‖)) * ha + (tilePortMass2 T st a *
    (massP (ofExec T st) (portSite T a) * massP (ofExec T st) (portSite T b) *
        ‖siteK (ofExec T st) (portSite T a) (portSite T b)‖)) * hb

/-- Global weights through the site kernel. -/
lemma portWt_site {M : MassState H.L} {p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}} (hp : p ∈ portAlive A₀ M)
    (hp' : p' ∈ portAlive A₀ M) :
    portWt (P := P) A₀ M p p' = portMu P.w P.q p * portMu P.w P.q p' *
      (massP M (portSiteOf p) * massP M (portSiteOf p') * ‖siteK M (portSiteOf p) (portSiteOf p')‖) := by
  unfold portWt portP portF
  rw [Matrix.of_apply, portK_site hp hp', norm_mul, norm_mul]
  unfold rootMu
  rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have ha := Real.mul_self_sqrt (portMu_nn P.hw_pos.le P.hq0.le p)
  have hb := Real.mul_self_sqrt (portMu_nn P.hw_pos.le P.hq0.le p')
  linear_combination (Real.sqrt (portMu P.w P.q p') * Real.sqrt (portMu P.w P.q p') *
    (massP M (portSiteOf p) * massP M (portSiteOf p') * ‖siteK M (portSiteOf p) (portSiteOf p')‖)) * ha +
    (portMu P.w P.q p * (massP M (portSiteOf p) * massP M (portSiteOf p') *
      ‖siteK M (portSiteOf p) (portSiteOf p')‖)) * hb

/-- **Step 1a**: the global weights on the box are the pulled back weights of the tile. -/
theorem boxPull_of_exec {e : Torus3D H.L → ℝ} {st : TileExecState P H T} (h : ExecOK T st)
    (hI : SlotInv T e st) (hA : st.curSt.activeSet ⊆ A₀) (a0 : PortIdx T) : BoxPull A₀ T e a0 st where
  pull p p' := by
    unfold locW pullW
    by_cases hQ : p ∈ boxQ A₀ T ∧ p' ∈ boxQ A₀ T
    swap
    · rw [ite_eq_right hQ]
      rcases not_and_or.1 hQ with h1 | h1
      · rw [show boxG T e p = 0 from ite_eq_right fun h2 => h1 (by simp [boxQ, h2])]; ring
      · rw [show boxG T e p' = 0 from ite_eq_right fun h2 => h1 (by simp [boxQ, h2])]; ring
    rw [ite_eq_left hQ]
    have h1 : portSiteOf p ∈ T.Q_0 := (Finset.mem_filter.1 hQ.1).2
    have h1' : portSiteOf p' ∈ T.Q_0 := (Finset.mem_filter.1 hQ.2).2
    rw [boxL_eq a0 h1, boxL_eq a0 h1', show boxG T e p = ‖liftGam T e p‖ ^ 2 from ite_eq_left h1,
      show boxG T e p' = ‖liftGam T e p'‖ ^ 2 from ite_eq_left h1']
    by_cases hal : p ∈ portAlive A₀ (ofExec T st) ∧ p' ∈ portAlive A₀ (ofExec T st)
    · have key : ∀ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}, ∀ hp : portSiteOf p ∈ T.Q_0,
          p ∈ portAlive A₀ (ofExec T st) →
          portMu P.w P.q p = ‖liftGam T e p‖ ^ 2 * tilePortMass2 T st (liftPort T p hp) := by
        intro p hp hpa
        have h2 := congrArg (fun z : ℂ => ‖z‖ ^ 2) ((alive_lift hI p hp).1 hpa).2
        rw [norm_mul, mul_pow] at h2
        unfold rootMu tileRoot at h2
        rwa [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (portMu_nn P.hw_pos.le P.hq0.le p),
          Real.sq_sqrt (hI.mass2_nn _)] at h2
      rw [portWt_site hal.1 hal.2, portW_exec_site h hI.mass2_nn, portSite_liftPort, portSite_liftPort,
        key p h1 hal.1, key p' h1' hal.2]
      ring
    · have h0 : portWt (P := P) A₀ (ofExec T st) p p' = 0 := by
        unfold portWt portF portK
        rw [Matrix.of_apply, Matrix.of_apply, ite_eq_right hal, norm_zero, mul_zero]
      rw [h0]
      rcases not_and_or.1 hal with h2 | h2
      · rcases (alive_lift hI p h1).2 h2 with h3 | h3
        · rw [h3]; simp
        · rw [GapAPre.portW_zero (Or.inl (le_antisymm (not_lt.1 h3) (hI.mass2_nn _)))]; ring
      · rcases (alive_lift hI p' h1').2 h2 with h3 | h3
        · rw [h3]; simp
        · rw [GapAPre.portW_zero (Or.inr (le_antisymm (not_lt.1 h3) (hI.mass2_nn _)))]; ring
  fib a := by
    rw [fibSum_box]
    by_cases hc : portSite T a ∈ A₀ ∧ (portSite T a ∈ T.slotList ∨ portIsBit T a = false)
    · exact Or.inl (ite_eq_left hc)
    · refine Or.inr ?_
      have h0 : tilePortMass2 T st a = 0 := by
        by_cases h1 : portSite T a ∈ st.curSt.activeSet
        · have h2 := not_or.1 fun h3 => hc ⟨hA h1, h3⟩
          exact mass2_bit_zero hI h2.1 (by simpa using h2.2)
        · exact mass2_off h1
      exact ⟨fun b => GapAPre.portW_zero (Or.inl h0), fun b => GapAPre.portW_zero (Or.inr h0)⟩

/-- The port masses are determined by the mass state. -/
lemma mass2_congr_exec {e : Torus3D H.L → ℝ} {st st' : TileExecState P H T} (hI : SlotInv T e st)
    (hI' : SlotInv T e st') (h : ofExec T st' = ofExec T st) :
    tilePortMass2 T st' = tilePortMass2 T st := by
  funext a
  have hact : st'.curSt.activeSet = st.curSt.activeSet := by
    have h1 := congrArg MassState.act h
    rwa [show (ofExec T st').act = _ from ofAcc_act _ _ _,
      show (ofExec T st).act = _ from ofAcc_act _ _ _] at h1
  by_cases hx : portSite T a ∈ st.curSt.activeSet
  swap
  · rw [mass2_off hx, mass2_off (hact ▸ hx)]
  have hx' : portSite T a ∈ st'.curSt.activeSet := hact ▸ hx
  have hm : st'.portMass (portSite T a) = st.portMass (portSite T a) := by
    have h1 := congrArg (fun M => MassState.mass M (portSite T a)) h
    rwa [exec_mass, exec_mass, ite_eq_left hx, ite_eq_left hx'] at h1
  refine GapAPre.portMass2_congr (by rw [hact]) (fun _ => ?_) hm
  by_cases hs : portSite T a ∈ T.slotList
  · have hq1 := P.hq_lt1.ne
    rcases hI.slot _ hs hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hI'.slot _ hs hx' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨fun _ => h1, fun _ => h3⟩
    · exact absurd (h4.symm.trans (hm.trans h2)) hq1
    · exact absurd (h2.symm.trans (hm.symm.trans h4)) hq1
    · exact ⟨fun h => absurd h h3, fun h => absurd h h1⟩
  · exact ⟨fun h => absurd h (hI'.other _ hs hx').1, fun h => absurd h (hI.other _ hs hx).1⟩

/-- The tile weights are determined by the mass state. -/
lemma portW_congr_exec {e : Torus3D H.L → ℝ} {st st' : TileExecState P H T} (hO : ExecOK T st)
    (hO' : ExecOK T st') (hI : SlotInv T e st) (hI' : SlotInv T e st')
    (h : ofExec T st' = ofExec T st) : GapAPre.portW T st' = GapAPre.portW T st := by
  funext a b
  rw [portW_exec_site hO hI.mass2_nn, portW_exec_site hO' hI'.mass2_nn, mass2_congr_exec hI hI' h, h]

/-! ### Step 1b -/

/-- **Step 1b.** The averages and the variances cost no more than the global `ℓ²` part on the box. -/
theorem boxF_split_le (e : Torus3D H.L → ℝ) (a0 : PortIdx T) (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ)
    (v : Torus3D H.L → ℂ) :
    ∑ a, ‖boxF T e a0 f v a - v (portSite T a)‖ ^ 2 + ∑ a, fibVar (boxL T a0) (boxG T e) f a ≤
      ∑ p ∈ boxQ A₀ T, ‖f p - v (portSiteOf p)‖ ^ 2 := by
  have h1 : ∀ a, ‖boxF T e a0 f v a - v (portSite T a)‖ ^ 2 + fibVar (boxL T a0) (boxG T e) f a =
      ∑ p, if boxL T a0 p = a then boxG T e p * ‖f p - v (portSite T a)‖ ^ 2 else 0 := by
    intro a
    by_cases hs : fibSum (boxL (A₀ := A₀) T a0) (boxG T e) a = 1
    · rw [fib_shift hs, show boxF T e a0 f v a = fibAvg (boxL T a0) (boxG T e) f a from ite_eq_left hs]
      ring
    · have h0 : fibSum (boxL (A₀ := A₀) T a0) (boxG T e) a = 0 := by
        rw [fibSum_box] at hs ⊢
        split_ifs at hs ⊢ with hc
        · exact absurd rfl hs
        · rfl
      unfold fibSum at h0
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun p _ => by
        split_ifs
        · exact boxG_nn e p
        · exact le_rfl)] at h0
      have hz : ∀ g : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℝ,
          ∑ p, (if boxL T a0 p = a then boxG T e p * g p else 0) = 0 := fun g => by
        refine Finset.sum_eq_zero fun p hp => ?_
        have := h0 p hp
        split_ifs at this ⊢ with hc
        · rw [this, zero_mul]
        · rfl
      unfold fibVar
      rw [hz, hz, show boxF T e a0 f v a = v (portSite T a) from ite_eq_right hs, sub_self, norm_zero]
      norm_num
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm, boxQ,
    Finset.sum_filter]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (boxL T a0 p) fun a => boxG T e p * ‖f p - v (portSite T a)‖ ^ 2,
    ite_eq_left (Finset.mem_univ _)]
  by_cases hQ : portSiteOf p ∈ T.Q_0
  · rw [ite_eq_left hQ, boxL_site a0 hQ]
    exact mul_le_of_le_one_left (sq_nonneg _) (boxG_le e p)
  · rw [ite_eq_right hQ, show boxG T e p = 0 from ite_eq_right hQ, zero_mul]

end

end Anderson3D.GapALegalForm
