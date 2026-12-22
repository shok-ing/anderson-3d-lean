import Anderson3D.AugRunKnorm

/-!
# The conversions of the real sweep change the moduli by the stored precision only

`StepNorm κ` at every step of the sequence of the real sweep, with `κ = convA / m`: a conversion replaces `A` by the
modulus of its stored version and keeps `Im r`. The phase of `A` is of the order of the disorder; it is not used here.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec
open AndersonTools TrialUpdates

noncomputable section

/-- The relative error of the moduli at a conversion. -/
def SiteConst.κc (c : SiteConst) : ℝ := convA c.Ma c.Cr c.e / c.m

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

lemma StepNorm.of_idle {L : ℕ} [NeZero L] {κ : ℝ} {M M' : MassState L} {i : Torus3D L}
    (h : (M'.site i).kind = (M.site i).kind) : StepNorm κ M M' i :=
  fun _ h1 h2 => absurd (h.trans h1) h2

/-- The modulus after a conversion. -/
theorem conv_norm {c : SiteConst} {lam2 t : ℝ} {e : SiteData} (h : SiteData₀ c lam2 t e) (hk : e.kind = .coupled)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖((preconvertSite t e).ℓ : ℂ)‖ ≤ (1 + c.κc) * ‖Replay.A_coupled e.a t e.rExact‖ := by
  set A := Replay.A_coupled e.a t e.rExact with hA
  set Ah := Replay.A_coupled e.a t e.rStored with hAh
  have hκ0 : 0 ≤ convA c.Ma c.Cr c.e := convA_nn h hk
  have hclose : ‖Ah - A‖ ≤ convA c.Ma c.Cr c.e :=
    A_stored_close ht ht1 (h.a_le hk) (h.r_le hk) (h.rS_le hk) (h.err hk)
  have hℓ : (preconvertSite t e).ℓ = ‖Ah‖ := by simp only [preconvertSite, hk, ↓reduceIte]; rfl
  rw [hℓ, Complex.norm_real, norm_norm]
  have h1 := norm_sub_norm_le Ah A
  have h2 : convA c.Ma c.Cr c.e ≤ c.κc * ‖A‖ := by
    unfold SiteConst.κc
    rw [div_mul_eq_mul_div, le_div_iff₀ c.m_pos]
    exact mul_le_mul_of_nonneg_left (h.A_ge hk) hκ0
  linarith

section Trial

variable {c : SiteConst} {T : TileConfig P H s l} {st0 : GlobalStageState H.L}
  {mass0 : Torus3D H.L → ℝ} {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}

/-- The preconversion step. -/
theorem trial_first_norm (hS : SlotsFresh c T st0 mass0) {B : MassState H.L}
    (hB : B.Same (ofAcc T.t st0 mass0)) (v : Torus3D H.L) :
    StepNorm c.κc B (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)) v := by
  have hs1 : (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).site v =
      if v ∈ T.preconvSet st0 then preconvertSite (mass0 v * T.t) (st0.site v) else st0.site v := rfl
  obtain ⟨b1, b2, b3, b4⟩ := hB.core v
  by_cases hc : v ∈ T.preconvSet st0 ∧ (st0.site v).kind = .coupled
  · obtain ⟨hv, hk⟩ := hc
    have hsl : v ∈ T.slotList := by
      have h := hv
      unfold TileConfig.preconvSet at h
      split_ifs at h <;> exact List.mem_toFinset.1 (Finset.mem_inter.1 h).1
    obtain ⟨hm, hD⟩ := hS v hsl (by rw [hk]; exact fun h => by cases h)
    rw [ite_eq_left hv, hm, one_mul] at hs1
    obtain ⟨k1, k2, k3, -, -⟩ := conv_scalar hD hk T.t_pos T.t_le_one
    have hBA : B.A v = Replay.A_coupled (st0.site v).a T.t (st0.site v).rExact := by
      rw [← hB.A_eq]
      unfold MassState.A
      rw [ofAcc_mass (by rw [hk]; exact fun h => by cases h), hm]
      change (if (st0.site v).kind = .coupled then
        Replay.A_coupled (st0.site v).a (1 * T.t) (st0.site v).rExact else _) = _
      rw [ite_eq_left hk, one_mul]
    have hBr : (B.site v).rExact = (st0.site v).rExact := b4.symm
    have hA' : (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).A v =
        ((preconvertSite T.t (st0.site v)).ℓ : ℂ) := by
      unfold MassState.A
      rw [hs1, ite_eq_right (by rw [k1]; exact fun h => by cases h)]
    have hn := conv_norm hD hk T.t_pos T.t_le_one
    have hA0 : 0 < ‖Replay.A_coupled (st0.site v).a T.t (st0.site v).rExact‖ := c.m_pos.trans_le (hD.A_ge hk)
    have hl0 : 0 < ‖((preconvertSite T.t (st0.site v)).ℓ : ℂ)‖ :=
      norm_pos_iff.2 (Complex.ofReal_ne_zero.2 k2.ne')
    refine fun _ _ _ => ⟨?_, ?_⟩
    · rw [hA', hBA, norm_div, div_le_iff₀ hA0]; exact hn
    · unfold massP pSite
      rw [hA', hBA, hs1, hBr, k3, mul_div_assoc', div_le_div_iff₀ hA0 hl0]
      have := mul_le_mul_of_nonneg_left hn hD.im_nn
      calc _ ≤ _ := this
        _ = _ := by ring
  · have hs2 : (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).site v = st0.site v := by
      rw [hs1]
      split_ifs with hv
      · exact preconvertSite_of_ne _ _ fun h => hc ⟨hv, h⟩
      · rfl
    exact .of_idle (by rw [hs2]; exact b1)

/-- A slot converts no coupled site. -/
theorem trial_slot_norm
    (hal : (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).spatialAlarm = false) (k : ℕ)
    (hk : k < T.numSlots) (v : Torus3D H.L) {κ : ℝ} :
    StepNorm κ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω))
      (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω)) v := by
  set st := runTileFreeM T st0 mass0 σ₀ A_pass k ω with hst
  have hI := (runTileFreeM_inv T st0 mass0 σ₀ A_pass ω k hk.le (noAlarm_all hal k hk.le)).1
  rw [← hst] at hI
  have hE : ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω) = ofExec T (stepTileExec T A_pass ω st) := rfl
  rw [hE]
  intro h0 h1 h2
  have g1 : (st.curSt.site v).kind = .coupled := h1
  have g2 : ((stepTileExec T A_pass ω st).curSt.site v).kind ≠ .coupled := h2
  have g0 : ((stepTileExec T A_pass ω st).curSt.site v).kind ≠ .terminal := MassState.mem_act.1 h0
  exfalso
  rcases step_sites T A_pass ω st v with ⟨h3, -⟩ | h3 | ⟨-, hkc, h3, -⟩ | ⟨hv, hnt, hka, -⟩
  · exact g2 (by rw [h3]; exact g1)
  · exact g0 h3
  · exact g2 (by rw [h3]; exact hkc)
  · obtain ⟨u1, -⟩ := (hI.site v).untouched hv hnt
    rcases hka with h4 | h4
    · rw [g1] at h4; cases h4
    · have := (preSiteM_slot (mass0 := mass0) v (hI.rem_sub v hv) (by rw [← u1]; exact g1)).1
      rw [h4] at this; cases this

theorem trialSeq_norm (hS : SlotsFresh c T st0 mass0)
    (hal : (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).spatialAlarm = false)
    {B : MassState H.L} (hB : B.Same (ofAcc T.t st0 mass0)) (m : ℕ) (hm : m < T.numSlots + 1) (v : Torus3D H.L) :
    StepNorm c.κc (trialSeq T st0 mass0 σ₀ A_pass ω B m) (trialSeq T st0 mass0 σ₀ A_pass ω B (m + 1)) v := by
  cases m with
  | zero => exact trial_first_norm hS hB v
  | succ m => exact trial_slot_norm hal m (by omega) v

end Trial

section Tile

variable {Ω : Type} {sch : SweepSchedule P H Ω s} {ω : Ω}

/-- The steps of one tile. -/
theorem tileSeq_norm {c : SiteConst} (hV : SweepScheduleValid sch) (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT)
    (d : TileDecision sch k)
    (hfr : ∀ v ∈ (sch.cfg k).Q_tile, (acc.st.site v).kind ≠ .terminal →
      acc.mass v = 1 ∧ SiteData₀ c (Replay.lambdaSq P.σ P.q H.m) (H.clock s) (acc.st.site v))
    (hal : d.accept = true → (mainEndM sch ω acc k).spatialAlarm = false)
    (hre : d.accept = false → d.retry ≠ none) (m : ℕ) (hm : m < tileLen sch k d) (v : Torus3D H.L) :
    StepNorm c.κc (tileSeq sch ω acc k d m) (tileSeq sch ω acc k d (m + 1)) v := by
  cases h : d.accept
  · cases hr : d.retry with
    | none => exact absurd hr (hre h)
    | some ω' =>
      have hS : SlotsFresh c (sch.retryCfg k) (rollbackM sch acc k) acc.mass := fun v hv hnt => by
        have hv' : v ∈ (sch.cfg k).Q_tile := by
          rw [← hV.retry_slots k]; exact List.mem_toFinset.2 hv
        obtain ⟨g1, g2⟩ := markPending_core acc.st (hardAddM sch acc k) v
        have hnt' : (acc.st.site v).kind ≠ .terminal := by rw [← g1.1]; exact hnt
        exact ⟨(hfr v hv' hnt').1, (hfr v hv' hnt').2.congr g1 g2⟩
      have hB : (accM sch acc).Same (ofAcc (sch.retryCfg k).t (rollbackM sch acc k) acc.mass) :=
        same_markPending _ _ _ _
      have hm' : m < (sch.retryCfg k).numSlots + 1 := by
        unfold tileLen at hm; rw [h, hr] at hm; exact hm
      have key := trialSeq_norm (σ₀ := sch.signOf (rollbackM sch acc k)) (A_pass := sch.A_pass)
        (ω := ω') hS (runTileFreeM_allAux_noAlarm _ (sch.hretry_aux _) _ _ _ _ _ _) hB m hm' v
      unfold tileSeq; rw [h, hr]; exact key
  · have hS : SlotsFresh c (sch.cfg k) acc.st acc.mass := fun v hv hnt =>
      hfr v (List.mem_toFinset.2 hv) hnt
    have hB : (accM sch acc).Same (ofAcc (sch.cfg k).t acc.st acc.mass) :=
      ⟨rfl, rfl, fun i => MassState.CoreEq.refl _, fun _ => rfl⟩
    have hm' : m < (sch.cfg k).numSlots + 1 := by
      unfold tileLen at hm; rw [h] at hm; exact hm
    have key := trialSeq_norm (σ₀ := sch.signOf acc.st) (A_pass := sch.A_pass) (ω := sch.seed k ω)
      hS (hal h) hB m hm' v
    unfold tileSeq; rw [h]; exact key

end Tile

section Sweep

variable {Ω : Type} {sch : SweepSchedule P H Ω s} {ω : Ω} {d : ∀ k, TileDecision sch k}
  {st0 : GlobalStageState H.L}

/-- **`ConvNorm` along the real sweep.** -/
theorem sweepSeq_convNorm (τ τ' ηs : Torus3D H.L → Bool) {c : SiteConst} (hV : SweepScheduleValid sch)
    (hT : SweepTruth sch ω st0 τ τ' ηs) (hC : TrialsCommitted sch ω d st0)
    (hD : ∀ v ∈ st0.activeSet, SiteData₀ c (Replay.lambdaSq P.σ P.q H.m) (H.clock s) (st0.site v)) :
    ConvNorm (sweepN sch d) (sweepSeq sch ω d st0) c.κc := by
  exact glue_step (N := sch.order.length)
    (R := fun M M' : MassState H.L => ∀ v, StepNorm c.κc M M' v)
    (sweepLen_pos (sch := sch) (d := d)) (sweepBlk_glue (ω := ω) (st0 := st0)) (fun j hj m hm => by
      unfold sweepLen at hm; rw [dite_eq_left hj] at hm
      unfold sweepBlk; rw [dite_eq_left hj]
      refine fun v => tileSeq_norm hV _ _ _ (fun v hv hnt => ?_) (hC.no_alarm j hj) (hC.retry _) m hm v
      have hS := swInv_prefixAccM sch ω d st0 τ τ' ηs hV hT hC j hj.le v
      obtain ⟨p, h1, -, h2⟩ := hS.fresh_of (todoAt_slot hV hj hv).1 hnt
      have h3 := hD v (by simpa [GlobalStageState.activeSet] using hS.e_nonterm hnt)
      rw [h1]
      exact ⟨h2, h3.congr ⟨rfl, rfl, rfl, rfl⟩ rfl⟩)

end Sweep

end

end Anderson3D.GapALegalForm
