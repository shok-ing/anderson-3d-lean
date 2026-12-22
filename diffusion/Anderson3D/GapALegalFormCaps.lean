import Anderson3D.GapALegalFormTrial
import Anderson3D.GapALegalRowReal

/-!
# Part A, O1/O2: the caps of one committed trial

* `trialCaps_of_outer`: `TrialCaps` at every prefix of a trial from the outer bounds of the trial, the
  entry data and the metric bound for a set which contains the terminals of all prefixes.
* `convStep_of_entry`: the preconversion is a `ConvStep` with diagonal error `O(t)`.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open AndersonTools TrialUpdates

noncomputable section

/-- Constants of the far estimate from the row constants, the passive cap and the kernel cap. -/
def farK (K : RowConst) (A_pass : ℝ) (hA : 0 ≤ A_pass) (ρ₁ : ℝ) (hρ : ρ₁ < 1) : FarConst where
  g := K.g
  ν := K.c / 48
  B_D := 2 * K.B_D
  A_out := 2 * A_pass
  C_A := K.M_A
  C_ρ := K.C_ρ
  ρ := ρ₁
  g_nn := by have := K.hc; unfold RowConst.g; positivity
  ν_pos := by have := K.hc; positivity
  B_nn := by have := K.hBD; positivity
  A_nn := by positivity
  C_A_nn := K.hMA
  C_ρ_nn := K.hCρ
  ρ_lt := hρ

/-- Diagonal error of the preconversion. -/
def convD (K : RowConst) (R : RunConst) : ℝ :=
  K.t * (K.M_A / R.m * K.C_ρ * (2 * K.M_A * R.g + K.M_A / R.m * K.C_ρ))

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {K : RowConst} {R : RunConst} {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}
  {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}

lemma preconv_slot {st : GlobalStageState H.L} {v : Torus3D H.L} (h : v ∈ T.preconvSet st) :
    v ∈ T.slotList := by
  unfold TileConfig.preconvSet at h
  split_ifs at h <;> exact List.mem_toFinset.1 (Finset.mem_inter.1 h).1

/-- **Caps at every prefix of a committed trial.** -/
theorem trialCaps_of_outer {Rv η ρ₁ : ℝ} (hρ : ρ₁ < 1) (hL : 3 ≤ H.L)
    (hLb : 4 * (Nat.ceil (2 * K.b) + 2) + 2 < H.L) (hA : 1 ≤ A_pass)
    (hg : max R.g (R.W₀ / R.m) ≤ A_pass) (hcs : CoordSmall P H η) (hF : TrialFits K R T A_pass Rv η)
    (hE : EntryOK K R T.t st0 mass0) (hS : EntrySites T Rv η (P.C_A + 2) σ₀ st0 mass0)
    (hout : GapLoc.OuterBound T A_pass fun k => runTileFreeM T st0 mass0 σ₀ A_pass k ω)
    (htwo : ∀ v ∈ st0.activeSet, mass0 v = 1 ∨ mass0 v = P.q) {T' : Finset (Torus3D H.L)}
    (hT' : ∀ k ≤ T.numSlots, (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSetᶜ ⊆ T')
    (hmetric : ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - K.b ≤
      ResetGeom.collapsedDist H.L T' x y) :
    TrialCaps (farK K A_pass (by linarith) ρ₁ hρ) T st0 mass0 σ₀ A_pass ω
      (ofAcc T.t st0 mass0).diag T.numSlots := by
  have hCA := C_A_pos P
  have hC0 : 0 ≤ P.C_A + 3 := by linarith
  have hent := entryCoord_init (by linarith) hF.conv hS
  rw [show P.C_A + 2 + 1 = P.C_A + 3 by ring] at hent
  have hiok := init_execOK hE σ₀
  have hal := noAlarm_all hout.no_alarm
  have hmid : ∀ k ≤ T.numSlots, ∀ i ∈ T.K_0, i ∈ st0.activeSet → ∀ j ∈ T.K_0, j ∈ st0.activeSet →
      ‖(runTileFreeM T st0 mass0 σ₀ A_pass k ω).fullG i j‖ ≤ 2 * A_pass := by
    intro k hk i hiK hi j hjK hj
    have hTr := tracked_runTileFreeM T st0 mass0 σ₀ A_pass k ω
    have hi0 : i ∈ (initTileExecStateM T st0 mass0 σ₀).curSt.activeSet := by rw [init_act]; exact hi
    have hj0 : j ∈ (initTileExecStateM T st0 mass0 σ₀).curSt.activeSet := by rw [init_act]; exact hj
    have h1 := (hout.records k hk).passU i (Finset.mem_inter.2 ⟨hiK, hi0⟩) j
      (Finset.mem_inter.2 ⟨hjK, hj0⟩)
    have h2 : (runTileFreeM T st0 mass0 σ₀ A_pass k ω).fullG i j =
        (initTileExecStateM T st0 mass0 σ₀).fullG i j +
          (runTileFreeM T st0 mass0 σ₀ A_pass k ω).recPassUnw i j := by rw [hTr.G i j]; ring
    have h3 := hE.pass_le hi hj
    rw [← init_res hE σ₀, ofExec_res hiok.hHG] at h3
    rw [h2]
    exact (norm_add_le _ _).trans (by linarith)
  have hpas : ∀ k ≤ T.numSlots, ActPassive A_pass (runTileFreeM T st0 mass0 σ₀ A_pass k ω) := by
    intro k hk i hiK hi j hjK hj
    have hTr := tracked_runTileFreeM T st0 mass0 σ₀ A_pass k ω
    have hi0 := hTr.act hi
    have hj0 := hTr.act hj
    rw [init_act] at hi0 hj0
    exact hmid k hk i hiK hi0 j hjK hj0
  have hmat := fun k (hk : k ≤ T.numSlots) => struct_free T st0 mass0 σ₀ ω hA hC0 hcs hF.small hent
    (matCore_init hL hE σ₀) hpas k hk (hal k hk)
  have hI := fun k (hk : k ≤ T.numSlots) =>
    runTileFreeM_inv T st0 mass0 σ₀ A_pass ω k hk (hal k hk)
  have hactE : ∀ k, (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act =
      (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSet := fun k => ofAcc_act _ _ _
  have hsite := fun k (hk : k ≤ T.numSlots) i
      (hi : i ∈ (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSet) =>
    siteOK_of_stInv hcs hent (hI k hk) i (Finset.mem_filter.1 hi).2
  have hAeq : ∀ k i, i ∈ (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSet →
      (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).A i =
        siteAv (H.clock s) ((runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.site i)
          ((runTileFreeM T st0 mass0 σ₀ A_pass k ω).portMass i) := fun k i hi => ofExec_A hi
  refine
    { le := le_rfl
      no_alarm := hal
      slot_one := fun v hv hva => (hS.slot v hv (Finset.mem_filter.1 hva).2).1
      two := htwo
      ok := fun k hk => ⟨(hmat k hk).inv, (hmat k hk).sqA⟩
      diag := fun k hk i => ?_
      mid := hmid
      dec := fun k hk => ?_
      coord := fun k hk i hi => ?_
      A_ne := fun k hk i hi => ?_ }
  · have h1 := diag_change_le hC0 hcs hent (b := initTileExecStateM T st0 mass0 σ₀)
      ⟨fun v => rfl, fun v => initM_portMass T st0 mass0 σ₀ v, fun v => rfl⟩ (hI k hk) i
    rw [ofExec_diag, ← init_diag hE σ₀]
    refine (h1.trans hF.fits.BD).trans (le_of_eq ?_)
    change K.B_D = 2 * K.B_D / 2
    ring
  · have hdamp : ∀ i ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act,
        K.c ≤ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).mass i *
          (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).t *
            ((ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).site i).rExact.im := fun i hi => by
      rw [hactE] at hi
      have h := hsite k hk i hi
      rw [exec_mass, ite_eq_left hi]
      exact hF.fits.c_le.trans (mul_le_mul (mul_le_mul_of_nonneg_right h.mass_lo T.t_pos.le) h.r_lo
        P.hcr_pos.le (mul_nonneg (P.hq0.le.trans h.mass_lo) T.t_pos.le))
    have hd := (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).decay hLb K.hc K.hc12 hdamp
      (by rw [hactE]; exact hT' k hk) hmetric
    exact fun x hx y hy => (hd x hx y hy).2
  · rw [hactE] at hi
    have h := hsite k hk i hi
    constructor
    · rw [hAeq k i hi]; exact h.A_hi.trans hF.fits.MA
    · change ‖(if ((runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.site i).kind = .coupled then
        ((runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.site i).rExact
        else ((runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.site i).rExact /
          (((runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.site i).ℓ : ℂ))‖ ≤ K.C_ρ
      split_ifs with hk'
      · exact h.r_hi.trans hF.fits.rho
      · have hl := h.A_lo
        unfold siteAv at hl; rw [ite_eq_right hk'] at hl
        rw [norm_div]
        exact (div_le_div₀ (C_r_pos P).le h.r_hi P.hcA_pos hl).trans hF.fits.rho'
  · rw [hactE] at hi
    have h := (hsite k hk i hi).A_lo
    rw [← hAeq k i hi] at h
    exact norm_pos_iff.1 (P.hcA_pos.trans_le h)

/-- **The preconversion step of a tile.** -/
theorem convStep_of_entry (hE : EntryOK K R T.t st0 mass0)
    (hslot : ∀ v ∈ T.slotList, v ∈ st0.activeSet → mass0 v = 1)
    (hA' : ∀ i ∈ st0.activeSet, ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).A i‖ ≤ K.M_A)
    {B : MassState H.L} (hB : (ofAcc T.t st0 mass0).Same B) :
    ConvStep T.Q_0 (convD K R) B (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)) := by
  have h0 : runTileFreeM T st0 mass0 σ₀ A_pass 0 ω = initTileExecStateM T st0 mass0 σ₀ := rfl
  rw [h0] at hA' ⊢
  set M := ofAcc T.t st0 mass0 with hMdef
  set M' := ofExec T (initTileExecStateM T st0 mass0 σ₀) with hM'def
  have hBact : B.act = M.act := hB.act_eq
  have hBA : B.A = M.A := hB.A_eq
  have hBres : B.res = M.res := hB.res_eq
  have hMact : M.act = st0.activeSet := ofAcc_act _ _ _
  have hact : M'.act = st0.activeSet := (ofAcc_act _ _ _).trans (init_act T st0 mass0 σ₀)
  have hres : M'.res = M.res := init_res hE σ₀
  have hmass : ∀ i, M'.mass i = M.mass i := fun i => by
    rw [hM'def, exec_mass, init_act, initM_portMass]
    change _ = if i ∈ st0.activeSet then mass0 i else 0
    by_cases hi : i ∈ st0.activeSet
    · simp only [hi, ↓reduceIte]
    · simp only [hi, ↓reduceIte]
  have hsite : ∀ i, M'.site i =
      if i ∈ T.preconvSet st0 then preconvertSite (mass0 i * T.t) (st0.site i) else st0.site i :=
    fun i => rfl
  have hA0 : ∀ i ∈ st0.activeSet, M.A i ≠ 0 := fun i hi =>
    norm_pos_iff.1 (R.m_pos.trans_le (hE.A_ge i hi))
  have hBwd : ∀ i, massWd B i = massWd M i := fun i => by
    obtain ⟨c1, c2, c3, c4⟩ := hB.core i
    unfold massWd; rw [c1, hB.U_eq', c3, hBres]
  have hsame : ∀ i, ¬ (i ∈ T.preconvSet st0 ∧ (st0.site i).kind = .coupled) →
      M'.A i = M.A i ∧ massWd M' i = massWd M i := fun i hc => by
    have hs : M'.site i = M.site i := by
      rw [hsite]
      split_ifs with hv
      · exact preconvertSite_of_ne _ _ fun h => hc ⟨hv, h⟩
      · rfl
    have hAi : M'.A i = M.A i := by unfold MassState.A; rw [hs, hmass]; rfl
    refine ⟨hAi, ?_⟩
    unfold massWd
    rw [M'.U_eq, M.U_eq, hAi, hres, hs]
    unfold MassState.rho; rw [hs]
  have hconv : ∀ i, i ∈ T.preconvSet st0 ∧ (st0.site i).kind = .coupled →
      M.mass i = 1 ∧ i ∈ T.Q_0 ∧ massWd M' i = M'.A i * M.res i i ∧
        massWd M i = M.A i * M.res i i - M.rho i := fun i ⟨hv, hk⟩ => by
    have hi : i ∈ st0.activeSet := by simp [GlobalStageState.activeSet, hk]
    have hsl := preconv_slot hv
    refine ⟨?_, T.htest_sub_Q0 (T.hslots_sub_test (List.mem_toFinset.2 hsl)), ?_, ?_⟩
    · change (if i ∈ st0.activeSet then mass0 i else 0) = 1
      rw [ite_eq_left hi, hslot i hsl hi]
    · have hne : ¬ (M'.site i).kind = .coupled := by
        rw [hsite, ite_eq_left hv]; exact preconvertSite_ne_coupled _ _
      unfold massWd MassState.A
      rw [ite_eq_right hne, ite_eq_right hne, hres]
    · unfold massWd
      rw [ite_eq_left (show (M.site i).kind = .coupled from hk), M.U_eq]
  have hD0 : ∀ i ∈ st0.activeSet, 0 ≤ convD K R := fun i hi => by
    have h1 := K.ht; have h2 := K.hMA; have h3 := K.hCρ; have h4 := R.m_pos
    have h5 := (norm_nonneg _).trans (hE.green_le i hi)
    unfold convD; positivity
  refine ⟨by rw [hBact, hact, hMact], fun i => (hmass i).trans (hB.mass i).symm, hB.t_eq.symm,
    fun x y => by rw [hBres, hres], fun i hi => ?_, fun i hi hQ => ?_, fun i hi => ?_⟩
  · rw [hBact, hMact] at hi
    rw [hB.mass, hBA]
    by_cases hc : i ∈ T.preconvSet st0 ∧ (st0.site i).kind = .coupled
    · rw [ite_eq_left (hconv i hc).1, div_mul_cancel₀ _ (hA0 i hi)]
    · rw [(hsame i hc).1]; split_ifs
      · exact div_mul_cancel₀ _ (hA0 i hi)
      · exact one_mul _
  · rw [hBact, hMact] at hi
    have hc : ¬ (i ∈ T.preconvSet st0 ∧ (st0.site i).kind = .coupled) := fun hc => hQ (hconv i hc).2.1
    rw [hB.mass, hBA, hBwd, (hsame i hc).2, (hsame i hc).1]
    split_ifs
    · rw [div_self (hA0 i hi), one_mul]
    · rw [one_mul]
  · rw [hBact, hMact] at hi
    rw [hB.mass, hBA, hBwd, hB.t_eq]
    by_cases hc : i ∈ T.preconvSet st0 ∧ (st0.site i).kind = .coupled
    · obtain ⟨c1, -, c2, c3⟩ := hconv i hc
      rw [ite_eq_left c1, c2, c3]
      have hAi := hA0 i hi
      have e : (M'.A i * M.res i i) ^ 2 - (M'.A i / M.A i * (M.A i * M.res i i - M.rho i)) ^ 2 =
          (M'.A i / M.A i * M.rho i) * (2 * M'.A i * M.res i i - M'.A i / M.A i * M.rho i) := by
        field_simp; ring
      have h1 : ‖M'.A i / M.A i‖ ≤ K.M_A / R.m := by
        rw [norm_div]; exact div_le_div₀ K.hMA (hA' i hi) R.m_pos (hE.A_ge i hi)
      have h2 : ‖M.rho i‖ ≤ K.C_ρ := (hE.coord i (by rw [hMact]; exact hi)).2.1
      have h3 : ‖M.res i i‖ ≤ R.g := hE.green_le i hi
      have hγ : 0 ≤ K.M_A / R.m := div_nonneg K.hMA R.m_pos.le
      have h4 : ‖M'.A i / M.A i * M.rho i‖ ≤ K.M_A / R.m * K.C_ρ := by
        rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) hγ
      have h5 : ‖2 * M'.A i * M.res i i‖ ≤ 2 * K.M_A * R.g := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        exact mul_le_mul (by linarith [hA' i hi]) h3 (norm_nonneg _) (by have := K.hMA; positivity)
      rw [e, norm_mul, norm_mul, Complex.norm_real, show M.t = K.t from hE.t_eq,
        Real.norm_of_nonneg K.ht.le]
      unfold convD
      exact mul_le_mul_of_nonneg_left (mul_le_mul h4 ((norm_sub_le _ _).trans (add_le_add h5 h4))
        (norm_nonneg _) (mul_nonneg hγ K.hCρ)) K.ht.le
    · rw [(hsame i hc).2, (hsame i hc).1]
      have : (if M.mass i = 1 then M.A i / M.A i else 1) = 1 := by
        split_ifs
        · exact div_self (hA0 i hi)
        · rfl
      rw [this, one_mul, sub_self, mul_zero, norm_zero]
      exact hD0 i hi

end

end Anderson3D.GapALegalForm
