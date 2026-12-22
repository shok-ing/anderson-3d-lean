import Anderson3D.GapALegalRowRun
import Anderson3D.GapAPreEntry
import Anderson3D.GapAPreRow

/-!
# Part A, O3: the end of a committed trial

A committed trial is the free run `runTileFreeM`: numerical stops are ignored, there is no spatial
alarm, and the records obey the outer bounds (`GapLoc.OuterBound`). `struct_free` is the structural
induction of `GapAPreStruct` for this run: the passive bound comes from the outer bounds and is used
at active sites of `K_0` only. `exitOK_of_outer`: the end of the trial satisfies `ExitOK`.
-/

namespace Anderson3D.GapALegal

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapA.Exec
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- Bound of the inverse at active sites of `K_0`. -/
def ActPassive (A_pass : ℝ) (st : TileExecState P H T) : Prop :=
  ∀ i ∈ T.K_0, i ∈ st.curSt.activeSet → ∀ j ∈ T.K_0, j ∈ st.curSt.activeSet →
    ‖st.fullG i j‖ ≤ 2 * A_pass

/-- Every step without spatial alarm has one of the four shapes, whatever the numerical stops. -/
theorem stepShape_of_noAlarm (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hnd : st.remSlots.Nodup) (hstop : st.stopped = false)
    (hal : (stepTileExec T A_pass ω st).spatialAlarm = false) :
    StepShape A_pass st (stepTileExec T A_pass ω st) := by
  revert hal
  by_cases hk : st.stepIdx < T.numSlots
  · by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
    · have herase := list_eraseIdx_eq_erase_of_nodup st.remSlots hnd _ hrem
      set x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem with hx_def
      have hx : x ∈ st.remSlots := List.getElem_mem hrem
      by_cases hterm : (st.curSt.site x).kind = .terminal
      · intro _
        have he : stepTileExec T A_pass ω st = { st with
            stepIdx := st.stepIdx + 1, remSlots := st.remSlots.erase x
            readCoords := insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords } := by
          unfold stepTileExec
          simp only [hk, hstop, hrem, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, ← hx_def, hterm,
            herase]
        rw [he]
        refine .skip _ _ _ List.erase_sublist (fun y hy hyr => ?_) rfl
        exact (List.mem_erase_of_ne (fun h => (Finset.mem_filter.mp hy).2 (by rw [h]; exact hterm))).2 hyr
      · by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
        · intro _
          refine .aux x (omegaAuxBit T ω ⟨st.stepIdx, hk⟩)
            (insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords) hx hterm haux ?_
          unfold stepTileExec
          simp only [hk, hstop, hrem, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, ← hx_def, hterm,
            haux, herase]
          rfl
        · have hc : (st.curSt.site x).kind = .coupled := by
            cases h : (st.curSt.site x).kind with
            | coupled => rfl
            | auxiliary => exact absurd (Or.inl h) haux
            | terminal => exact absurd h hterm
          have hall : T.allAux = false := by
            cases h : T.allAux with
            | false => rfl
            | true => exact absurd (Or.inr h) haux
          by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
          · cases hab : (casc st x (omegaFinalSign T st.savedSign ω)).aborted with
            | true =>
              have hab' := hab
              unfold casc at hab'
              intro h
              unfold stepTileExec at h
              simp only [hk, hstop, hrem, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, ← hx_def,
                hterm, haux, hrev, and_self, hab'] at h
              exact Bool.noConfusion h
            | false =>
              intro _
              have hab' := hab
              unfold casc at hab'
              have he : ∃ rc far, stepTileExec T A_pass ω st = advanceTileRecords T A_pass st
                  (preCasc st x (omegaFinalSign T st.savedSign ω) rc)
                  (cascPorts st (casc st x (omegaFinalSign T st.savedSign ω)).queried) far := by
                refine ⟨?_, ?_, ?_⟩
                rotate_left 2
                · unfold stepTileExec
                  simp only [hk, hstop, hrem, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
                    ← hx_def, hterm, haux, hrev, and_self, hab', herase]
                  rfl
              obtain ⟨rc, far, he⟩ := he
              exact .casc x _ rc far hx hc hall hrev.1 hab he
          · intro _
            have he : ∃ rc, stepTileExec T A_pass ω st = advanceTileRecords T A_pass st
                (preCpl st x (omegaNextFlip T ω x) rc) (bitPorts T x) (fun _ _ => true) := by
              refine ⟨?_, ?_⟩
              rotate_left
              · unfold stepTileExec
                simp only [hk, hstop, hrem, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, ← hx_def,
                  hterm, haux, hrev, herase]
                rfl
            obtain ⟨rc, he⟩ := he
            exact .cpl x _ rc hx hc hall he
    · intro _
      have he : stepTileExec T A_pass ω st = { st with
          stepIdx := st.stepIdx + 1, remSlots := st.remSlots
          readCoords := insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords } := by
        unfold stepTileExec
        simp only [hk, hstop, hrem, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      rw [he]
      exact .skip _ _ _ (List.Sublist.refl _) (fun _ _ h => h) rfl
  · intro _
    have he : stepTileExec T A_pass ω st = { st with
        stepIdx := st.stepIdx + 1, remSlots := st.remSlots, readCoords := st.readCoords } := by
      unfold stepTileExec
      simp only [hk, ↓reduceDIte]
    rw [he]
    exact .skip _ _ _ (List.Sublist.refl _) (fun _ _ h => h) rfl

/-- **Readiness**, from the passive bound at active sites of `K_0` only. -/
theorem stepReady_of_act {η C0 A_pass : ℝ} {σ₀ : Torus3D H.L → Bool} {ω : TileOmega P H T}
    {pre : Torus3D H.L → SiteData} {m0 : Torus3D H.L → ℝ} {st : TileExecState P H T}
    (hA : 1 ≤ A_pass) (hC0 : 0 ≤ C0) (hcs : CoordSmall P H η) (hts : TileSmall T A_pass C0)
    (hent : EntryCoord T η C0 σ₀ pre m0)
    (hslot : ∀ v ∈ T.slotList, (pre v).kind = .coupled → T.allAux = false ∧ (pre v).pending = false)
    (hI : StInv T σ₀ ω pre m0 st) (hc : MatCore st) (hpas : ActPassive A_pass st) :
    StepReady st := by
  have hCA := C_A_pos P
  have hCr := C_r_pos P
  have hcA := P.hcA_pos
  have hC1 : 0 ≤ C0 + P.C_A + 1 := by linarith
  have hok := fun v hv => siteOK_of_stInv hcs hent hI v hv
  have hrem : ∀ x ∈ st.remSlots, (st.curSt.site x).kind ≠ .terminal →
      st.curSt.site x = pre x ∧ st.portMass x = 1 ∧ (st.curSt.site x).clockIdx = s :=
    fun x hx hk => rem_untouched hent hI hx hk
  have hK0 : ∀ x ∈ st.remSlots, x ∈ T.K_0 := fun x hx =>
    T.hslots_sub_K0 (List.mem_toFinset.mpr (hI.1.rem_sub x hx))
  have hGx : ∀ x ∈ st.remSlots, (st.curSt.site x).kind ≠ .terminal → ‖st.fullG x x‖ ≤ 2 * A_pass :=
    fun x hx hk => hpas x (hK0 x hx) (mem_active_of_ne hk) x (hK0 x hx) (mem_active_of_ne hk)
  refine ⟨hI.1.rem_nd, fun x hx ha => (hrem x hx (Finset.mem_filter.mp ha).2).2.1,
    fun x hx hk => ?_, fun hall x hx hk => ?_, fun x hx hk => ?_, fun x hx hk f => ⟨?_, ?_⟩,
    fun x hx hk ξ => ?_, fun i hi h0 => ?_, fun _ x hx hk fin hab => ?_⟩
  · have h := hrem x hx (by rw [hk]; decide)
    have h1 := (hok x (by rw [hk]; decide)).cons hk
    rw [h.2.1, one_mul] at h1; exact h1
  · have h := hrem x hx (by rw [hk]; decide)
    have := (hslot x (hI.1.rem_sub x hx) (h.1 ▸ hk)).1
    rw [hall] at this; cases this
  · exact hcA.trans_le ((hok x (by rw [hk]; decide)).ell_bounds hk).1
  · have h := hrem x hx (by rw [hk]; decide)
    have ho := hok x (by rw [hk]; decide)
    exact (moebius_bounds ho.r_hi (abs_coupled_delta_le T.hs_lt (ho.rep hk) h.2.2 _ f) hcs.half).1
  · have h := hrem x hx (by rw [hk]; decide)
    have ho := hok x (by rw [hk]; decide)
    have hΔ := abs_coupled_delta_le T.hs_lt (ho.rep hk) h.2.2 (st.savedSign x) f
    refine one_add_ne_zero ?_
    have hU : ‖tileDiagU T st x‖ ≤ P.C_A * (2 * A_pass) + P.C_r := by
      have he : tileDiagU T st x = tileSiteA T st x * st.fullG x x - (st.curSt.site x).rExact := by
        unfold tileDiagU tileSiteA Replay.U_coupled; rw [ite_eq_left hk, ite_eq_left hk]
      rw [he]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ho.r_hi)
      rw [norm_mul]
      exact mul_le_mul ho.A_hi (hGx x hx (by rw [hk]; decide)) (norm_nonneg _) hCA.le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul hΔ hU (norm_nonneg _) (by linarith [lam_nonneg H])).trans hts.den_cpl
  · have hnt : (st.curSt.site x).kind ≠ .terminal := by rw [hk]; decide
    have ho := hok x hnt
    have hell := ho.ell_bounds hk
    have hell0 : 0 < (st.curSt.site x).ℓ := hcA.trans_le hell.1
    have hxa := mem_active_of_ne hnt
    refine one_add_ne_zero ?_
    have hWx : ‖tilePhysW T st x x‖ ≤ P.C_A * (2 * A_pass) := by
      have he : tilePhysW T st x x = tileSiteA T st x * st.fullG x x := by
        unfold tilePhysW TrialUpdates.physW
        simp only [hk, reduceCtorEq, decide_false, Bool.false_eq_true, and_false, ↓reduceIte,
          sub_zero]
        rw [← hc.sqA x hxa]; ring
      rw [he, norm_mul]
      exact mul_le_mul ho.A_hi (hGx x hx (by rw [hk]; decide)) (norm_nonneg _) hCA.le
    have hw0 := P.hw_pos.le
    have hw1 : P.w ≤ 1 := by unfold ScaleParams.w; linarith [P.hq0]
    have hwt : P.w * T.t ≤ T.t := mul_le_of_le_one_left T.t_pos.le hw1
    have hv : ‖((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
        ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)‖ ≤
        Real.sqrt T.t * (1 + P.C_r / P.c_A) := by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤ Real.sqrt T.t := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_signVal, one_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt hwt
      have h2 : ‖((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)‖ ≤
          Real.sqrt T.t * (P.C_r / P.c_A) := by
        rw [norm_div, norm_mul, Complex.norm_of_nonneg (mul_nonneg hw0 T.t_pos.le),
          Complex.norm_of_nonneg hell0.le, mul_div_assoc]
        refine mul_le_mul (hwt.trans (t_le_sqrt T)) ?_ (by positivity) (Real.sqrt_nonneg _)
        exact div_le_div₀ hCr.le ho.r_hi hcA hell.1
      linarith
    rw [norm_mul]
    exact (mul_le_mul hv hWx (norm_nonneg _) (by positivity)).trans hts.den_aux
  · have hA0 := hc.sqA i hi
    rw [h0, mul_zero] at hA0
    have := (hok i (Finset.mem_filter.mp hi).2).A_lo
    rw [← tileSiteA_eq_siteAv, ← hA0, norm_zero] at this
    linarith
  · refine ⟨2 * A_pass, by linarith, fun a ha b hb => ?_, ?_⟩
    · have hsub := casc_sub_K0 st (hI.1.rem_sub x hx) fin
      have hact := casc_sub_active st x fin (mem_active_of_ne (by rw [hk]; decide))
      exact hpas a (hsub ha) (hact ha) b (hsub hb) (hact hb)
    · have := casc_shift_sum_le hC1 hok hk fin hab
      exact (mul_le_mul_of_nonneg_left this (by linarith)).trans hts.casc


/-- **Matrix identities along the free run**, from absence of alarm and the active passive bound. -/
theorem struct_free {η C0 A_pass : ℝ} (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (ω : TileOmega P H T)
    (hA : 1 ≤ A_pass) (hC0 : 0 ≤ C0) (hcs : CoordSmall P H η) (hts : TileSmall T A_pass C0)
    (hent : EntryCoord T η C0 σ₀ (preSiteM T st0 mass0) (preMass st0 mass0))
    (hmat : MatCore (initTileExecStateM T st0 mass0 σ₀))
    (hpas : ∀ k ≤ T.numSlots, ActPassive A_pass (runTileFreeM T st0 mass0 σ₀ A_pass k ω))
    (k : ℕ) (hk : k ≤ T.numSlots)
    (hal : (runTileFreeM T st0 mass0 σ₀ A_pass k ω).spatialAlarm = false) :
    MatCore (runTileFreeM T st0 mass0 σ₀ A_pass k ω) := by
  induction k with
  | zero => exact hmat
  | succ k ih =>
    have hal0 := runTileFreeM_noAlarm_prev T st0 mass0 σ₀ A_pass ω k hal
    have h0 := ih (by omega) hal0
    have hI := runTileFreeM_inv T st0 mass0 σ₀ A_pass ω k (by omega) hal0
    have hstop := (runTileFreeM_stopped T st0 mass0 σ₀ A_pass ω k).trans hal0
    have hsh := stepShape_of_noAlarm A_pass ω (runTileFreeM T st0 mass0 σ₀ A_pass k ω) hI.1.rem_nd
      hstop hal
    have h1 := matCore_step hsh h0 (stepReady_of_act hA hC0 hcs hts hent
      (fun v hv h => preSiteM_slot v hv h) hI h0 (hpas k (by omega)))
    exact h1.congr rfl rfl rfl rfl

/-- The constants of the row lemmas fit those of the scale parameters. -/
structure RunFits (K : RowConst) (R : RunConst) (T : TileConfig P H s l) (C0 : ℝ) : Prop where
  c_le : K.c ≤ P.q * T.t * P.c_r
  MA : P.C_A ≤ K.M_A
  rho : P.C_r ≤ K.C_ρ
  rho' : P.C_r / P.c_A ≤ K.C_ρ
  BD : 2 * H.lam + 2 * cShift P C0 * Real.sqrt T.t ≤ K.B_D
  Ma : H.lam ≤ R.M_a
  Cr : P.C_r + R.e ≤ R.C_r
  half : 4 * H.lam * R.C_r ≤ 1
  m : R.m ≤ P.c_A

/-- Stored error after the Moebius update of a coupled slot. -/
lemma stored_update {r r' : ℂ} {Δ Cr lam e : ℝ} (hr : ‖r‖ ≤ Cr) (hr' : ‖r'‖ ≤ Cr)
    (hΔ : |Δ| ≤ 2 * lam) (hsm : 4 * lam * Cr ≤ 1) (he : ‖r' - r‖ ≤ e / 4) :
    ‖r' / (1 - (Δ : ℂ) * r') - r / (1 - (Δ : ℂ) * r)‖ ≤ e := by
  have hden : ∀ z : ℂ, ‖z‖ ≤ Cr → 1 / 2 ≤ ‖1 - (Δ : ℂ) * z‖ := fun z hz => by
    have h1 : ‖(Δ : ℂ) * z‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := mul_le_mul hΔ hz (norm_nonneg _) ((abs_nonneg _).trans hΔ)
      linarith
    have h2 := norm_sub_norm_le (1 : ℂ) ((Δ : ℂ) * z)
    rw [norm_one] at h2; linarith
  have h1 := hden r hr
  have h2 := hden r' hr'
  have n1 : 1 - (Δ : ℂ) * r ≠ 0 := norm_pos_iff.1 (by linarith)
  have n2 : 1 - (Δ : ℂ) * r' ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [show r' / (1 - (Δ : ℂ) * r') - r / (1 - (Δ : ℂ) * r) =
    (r' - r) / ((1 - (Δ : ℂ) * r') * (1 - (Δ : ℂ) * r)) by
      rw [div_sub_div _ _ n2 n1]; congr 1; ring, norm_div, norm_mul]
  have h3 : 1 / 4 ≤ ‖1 - (Δ : ℂ) * r'‖ * ‖1 - (Δ : ℂ) * r‖ := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  have h4 : 0 ≤ e := by linarith [norm_nonneg (r' - r)]
  nlinarith

/-- **The end of a trial with the outer bounds satisfies `ExitOK`.** -/
theorem exitOK_of_outer {K : RowConst} {R : RunConst} {η C0 A_pass : ℝ}
    {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ} {σ₀ : Torus3D H.L → Bool}
    {ω : TileOmega P H T} (hL : 3 ≤ H.L) (hE : EntryOK K R T.t st0 mass0) (hA : 1 ≤ A_pass)
    (hg : max R.g (R.W₀ / R.m) ≤ A_pass) (hC0 : 0 ≤ C0) (hcs : CoordSmall P H η) (hts : TileSmall T A_pass C0)
    (hent : EntryCoord T η C0 σ₀ (preSiteM T st0 mass0) (preMass st0 mass0)) (hF : RunFits K R T C0)
    (hout : GapLoc.OuterBound T A_pass fun k => runTileFreeM T st0 mass0 σ₀ A_pass k ω) :
    ExitOK K R T st0 mass0 (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω) := by
  have hiok := init_execOK hE σ₀
  have hpas : ∀ k ≤ T.numSlots, ActPassive A_pass (runTileFreeM T st0 mass0 σ₀ A_pass k ω) := by
    intro k hk i hiK hi j hjK hj
    have hTr := tracked_runTileFreeM T st0 mass0 σ₀ A_pass k ω
    have hi0 := hTr.act hi
    have hj0 := hTr.act hj
    have h1 := (hout.records k hk).passU i (Finset.mem_inter.2 ⟨hiK, hi0⟩) j
      (Finset.mem_inter.2 ⟨hjK, hj0⟩)
    have h2 : (runTileFreeM T st0 mass0 σ₀ A_pass k ω).fullG i j =
        (initTileExecStateM T st0 mass0 σ₀).fullG i j +
          (runTileFreeM T st0 mass0 σ₀ A_pass k ω).recPassUnw i j := by rw [hTr.G i j]; ring
    rw [init_act] at hi0 hj0
    have h3 := hE.pass_le hi0 hj0
    rw [← init_res hE σ₀, ofExec_res hiok.hHG] at h3
    rw [h2]
    exact (norm_add_le _ _).trans (by linarith)
  have hal := hout.no_alarm
  have hmat := struct_free T st0 mass0 σ₀ ω hA hC0 hcs hts hent (matCore_init hL hE σ₀) hpas
    T.numSlots le_rfl hal
  have hI := runTileFreeM_inv T st0 mass0 σ₀ A_pass ω T.numSlots le_rfl hal
  have hCr := C_r_pos P
  have hpre : ∀ i, (preSiteM T st0 mass0 i).kind = .coupled → preSiteM T st0 mass0 i = st0.site i :=
    fun i hk' => by
      unfold preSiteM at hk' ⊢
      split_ifs at hk' ⊢ with hi
      · exact absurd hk' (preconvertSite_ne_coupled _ _)
      · rfl
  have hdiag : ∀ i, ‖tilePhysDiag T (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω) i -
      (ofAcc T.t st0 mass0).diag i‖ ≤ K.B_D := fun i => by
    rw [← init_diag hE σ₀]
    exact (diag_change_le hC0 hcs hent (b := initTileExecStateM T st0 mass0 σ₀)
      ⟨fun v => rfl, fun v => initM_portMass T st0 mass0 σ₀ v, fun v => rfl⟩ hI i).trans hF.BD
  set fin := runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω with hfin
  refine ⟨⟨hmat.inv, hmat.sqA⟩, fun i _ => ?_, fun i _ => hdiag i⟩
  have hact : i ∈ fin.curSt.activeSet → (fin.curSt.site i).kind ≠ .terminal :=
    fun hi => (Finset.mem_filter.1 hi).2
  have hA' : ∀ _ : i ∈ fin.curSt.activeSet, (ofAcc T.t fin.curSt fin.portMass).A i =
      siteAv (H.clock s) (fin.curSt.site i) (fin.portMass i) := fun hi => ofExec_A hi
  refine ⟨fun hi => ?_, fun hk => ?_, fun hi => ?_, fun hi => ?_⟩
  · have h := siteOK_of_stInv hcs hent hI i (hact hi)
    exact ⟨P.hq0.trans_le h.mass_lo, h.mass_hi⟩
  · have hS := hI.1.site i
    have hnt : (fin.curSt.site i).kind ≠ .terminal := by rw [hk]; decide
    have h := siteOK_of_stInv hcs hent hI i hnt
    have hpn := hS.pre_nonterm hnt
    have ha : |(fin.curSt.site i).a| ≤ R.M_a := by
      refine le_trans ?_ hF.Ma
      have h1 := h.cons hk
      have h2 : 0 ≤ fin.portMass i * H.clock s :=
        mul_nonneg (P.hq0.le.trans h.mass_lo) (H.clock_pos s).le
      exact Real.abs_le_sqrt (by linarith)
    have hrE : ‖(fin.curSt.site i).rExact‖ ≤ P.C_r := h.r_hi
    have herr : ‖(fin.curSt.site i).rStored - (fin.curSt.site i).rExact‖ ≤ R.e ∧
        (fin.portMass i = 1 →
          ‖(fin.curSt.site i).rStored - (fin.curSt.site i).rExact‖ ≤ R.e / 4) := by
      clear ha h hA' hrE hact hdiag hmat hpas hal
      revert hS hk hnt
      generalize fin.curSt.site i = cur
      generalize fin.portMass i = pm
      intro hk hS hnt
      cases hS with
      | keep hkeep =>
        have h0 := hpre i hk
        have hk0 : (st0.site i).kind = .coupled := h0 ▸ hk
        have hia : i ∈ st0.activeSet := by simp [GlobalStageState.activeSet, hk0]
        obtain ⟨-, -, -, h1, h2⟩ := (hE.site i).cpl hk0
        rw [h0]
        refine ⟨h1, fun hm => h2 ?_⟩
        unfold preMass at hm; rwa [ite_eq_left hia] at hm
      | coup hs hr hk' hrev =>
        have h0 := hpre i hk'
        have hk0 : (st0.site i).kind = .coupled := h0 ▸ hk'
        have hia : i ∈ st0.activeSet := by simp [GlobalStageState.activeSet, hk0]
        obtain ⟨-, h1, h2, -, h3⟩ := (hE.site i).cpl hk0
        obtain ⟨hm1, hck⟩ := hent.slot i hs hpn
        have hrep := (hent.site i hpn).rep hk'
        have hΔ := abs_coupled_delta_le T.hs_lt hrep hck (σ₀ i) (omegaNextFlip T ω i)
        have hm0 : mass0 i = 1 := by unfold preMass at hm1; rwa [ite_eq_left hia] at hm1
        refine ⟨?_, fun hq => absurd hq P.hq_lt1.ne⟩
        exact stored_update (r := (preSiteM T st0 mass0 i).rExact)
          (r' := (preSiteM T st0 mass0 i).rStored) (by rw [h0]; exact h1) (by rw [h0]; exact h2)
          hΔ hF.half (by rw [h0]; exact h3 hm0)
      | aux hs hr hk' ξ =>
        exact absurd (show (preSiteM T st0 mass0 i).kind = .coupled from hk) (by rw [hk']; decide)
      | term x hx hrev hd hk' hp sd h1 h2 h3 => exact absurd h1 hnt
    refine ⟨ha, hrE.trans (by linarith [hF.Cr, R.e_nn]), ?_, herr.1, herr.2⟩
    have h5 := norm_sub_norm_le (fin.curSt.site i).rStored (fin.curSt.site i).rExact
    linarith [hF.Cr, herr.1]
  · have h := (siteOK_of_stInv hcs hent hI i (hact hi)).A_lo
    rw [← hA' hi] at h; exact hF.m.trans h
  · have h := siteOK_of_stInv hcs hent hI i (hact hi)
    refine ⟨?_, ?_, ?_⟩
    · have h1 := h.A_hi
      rw [← hA' hi] at h1; exact h1.trans hF.MA
    · change ‖(if (fin.curSt.site i).kind = .coupled then (fin.curSt.site i).rExact
        else (fin.curSt.site i).rExact / ((fin.curSt.site i).ℓ : ℂ))‖ ≤ _
      split_ifs with hk
      · exact h.r_hi.trans hF.rho
      · have hl := h.A_lo
        unfold siteAv at hl; rw [ite_eq_right hk] at hl
        rw [norm_div]
        exact (div_le_div₀ hCr.le h.r_hi P.hcA_pos hl).trans hF.rho'
    · exact hF.c_le.trans (mul_le_mul (mul_le_mul_of_nonneg_right h.mass_lo T.t_pos.le) h.r_lo
        P.hcr_pos.le (mul_nonneg (P.hq0.le.trans h.mass_lo) T.t_pos.le))

end

end Anderson3D.GapALegal
