import Anderson3D.GapAPreCaps
import Anderson3D.GapAExec2Outcome
import Anderson3D.GapALegalRowRun

/-!
# Part A, prestates: the entry state of a trial, from the accumulator state before it

The accumulator state `(st0, mass0)` is arbitrary, and so are the configuration and the sign map:
the main trial and the all-auxiliary retry are both instances.

* `EntrySites`: coordinates of `(st0, mass0)`; `entryCoord_init`: after the preconversion they give
  `EntryCoord`.
* `EntrySites.rollback`: rolling back a trial (marking sites pending) keeps `EntrySites`.
* `matCore_init`, `entryRows_init`: the matrix facts and the row caps after the preconversion, from
  `GapALegal.EntryOK` and the caps before it.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open Anderson3D.GapALegal
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

lemma isEntry_init (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (σ₀ : Torus3D H.L → Bool) : IsEntry σ₀ (preSiteM T st0 mass0) (preMass st0 mass0)
      (initTileExecStateM T st0 mass0 σ₀) where
  site _ := rfl
  mass v := initM_portMass T st0 mass0 σ₀ v
  sign _ := rfl

/-- **Coordinates of the accumulator state before a trial**, inside the windows of `P` with margin
`2 η`. The slots of the tile have not been updated in this sweep. -/
structure EntrySites (T : TileConfig P H s l) (R η C0 : ℝ) (σ₀ : Torus3D H.L → Bool)
    (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ) : Prop where
  site : ∀ v, (st0.site v).kind ≠ .terminal →
    SiteOK P H s (P.c_r + 2 * η) (P.C_r - 2 * η) (P.c_A + 2 * η) (P.C_A - 2 * η) C0 (σ₀ v)
      (st0.site v) (mass0 v)
  slot : ∀ v ∈ T.slotList, (st0.site v).kind ≠ .terminal → mass0 v = 1 ∧ (st0.site v).clockIdx = s
  stored : ∀ v, (st0.site v).kind = .coupled → ‖(st0.site v).rStored‖ ≤ R

/-- Smallness for the preconversion; `R` bounds the stored values. -/
structure ConvSmall (T : TileConfig P H s l) (R η : ℝ) : Prop where
  hR : 1 ≤ R
  small : R * H.lam ≤ 1 / 8
  eta : 0 ≤ η
  r : 3 * R ^ 2 * H.lam ≤ η
  A_lo : P.c_A + η + 3 * (R * H.lam) ≤ 1
  A_hi : 1 + 3 * (R * H.lam) ≤ P.C_A - η
  a : 5 / 2 * R * Real.sqrt T.t ≤ 1

/-- Preconversion of one coupled site at its clock. -/
theorem siteOK_preconvert {R η C0 : ℝ} (hs : s < H.m) (hc : ConvSmall T R η) {sg : Bool}
    {sd : SiteData}
    (h : SiteOK P H s (P.c_r + 2 * η) (P.C_r - 2 * η) (P.c_A + 2 * η) (P.C_A - 2 * η) C0 sg sd 1)
    (hC0 : 0 ≤ C0) (hk : sd.kind = .coupled) (hst : ‖sd.rStored‖ ≤ R) :
    SiteOK P H s (P.c_r + η) (P.C_r - η) (P.c_A + η) (P.C_A - η) (C0 + 1) sg
      (preconvertSite (H.clock s) sd) 1 := by
  have hlam := lam_nonneg H
  have ht := H.clock_pos s
  have hR0 : 0 ≤ R := by linarith [hc.hR]
  have hcl : sd.clockIdx ≤ H.m := h.clock.elim (fun h => by rw [h]; exact hs.le)
    (fun h => by rw [h]; exact hs)
  have ha : |sd.a| ≤ H.lam := by
    rw [h.rep hk]; exact abs_reportVal_le H hs hcl sg
  obtain ⟨-, -, h3, h4⟩ := preconvert_bounds hc.hR hc.small s sd hk hst ha
  have hell : (preconvertSite (H.clock s) sd).ℓ =
      ‖Replay.A_coupled sd.a (H.clock s) sd.rStored‖ := by unfold preconvertSite; rw [ite_eq_left hk]
  have hk' : (preconvertSite (H.clock s) sd).kind = .auxiliary := by
    unfold preconvertSite; rw [ite_eq_left hk]
  have hck : (preconvertSite (H.clock s) sd).clockIdx = sd.clockIdx := by
    unfold preconvertSite; rw [ite_eq_left hk]
  have hne : (preconvertSite (H.clock s) sd).kind ≠ .coupled := by rw [hk']; decide
  have hA1 := Buf0.norm_A_coupled_sub_one_le sd.a (H.clock s) sd.rStored ht.le
  have hA3 : 2 * |sd.a| * ‖sd.rStored‖ + H.clock s * ‖sd.rStored‖ ^ 2 ≤ 3 * (R * H.lam) := by
    have hrn := norm_nonneg sd.rStored
    have ha1 : |sd.a| * ‖sd.rStored‖ ≤ H.lam * R := mul_le_mul ha hst hrn hlam
    have ha2 : H.clock s * ‖sd.rStored‖ ^ 2 ≤ H.lam ^ 2 * R ^ 2 :=
      mul_le_mul (clock_le_lam_sq H s) (pow_le_pow_left₀ hrn hst 2) (by positivity) (by positivity)
    have ha3 : (R * H.lam) ^ 2 ≤ R * H.lam := by
      have : 0 ≤ R * H.lam := mul_nonneg hR0 hlam
      nlinarith [hc.small]
    nlinarith
  have hℓ1 : |(preconvertSite (H.clock s) sd).ℓ - 1| ≤ 3 * (R * H.lam) := by
    rw [hell]
    have := abs_norm_sub_norm_le (Replay.A_coupled sd.a (H.clock s) sd.rStored) 1
    rw [norm_one] at this
    exact this.trans (hA1.trans hA3)
  obtain ⟨hℓa, hℓb⟩ := abs_le.mp hℓ1
  have hℓ0 : 0 ≤ (preconvertSite (H.clock s) sd).ℓ := by rw [hell]; exact norm_nonneg _
  have hAv : ‖siteAv (H.clock s) (preconvertSite (H.clock s) sd) 1‖ =
      (preconvertSite (H.clock s) sd).ℓ := by
    unfold siteAv; rw [ite_eq_right hne, Complex.norm_of_nonneg hℓ0]
  have hη := hc.r
  have hrd := h4.trans hη
  refine ⟨?_, ?_, ?_, ?_, fun _ => hℓ0, h.mass_lo, h.mass_hi, fun h' => absurd h' hne,
    fun h' => absurd h' hne, by rw [hck]; exact h.clock, fun _ _ => ?_⟩
  · have h5 := (Complex.abs_im_le_norm _).trans hrd
    rw [Complex.sub_im] at h5
    linarith [(abs_le.mp h5).1, h.r_lo]
  · have h5 := norm_sub_norm_le (preconvertSite (H.clock s) sd).rExact sd.rExact
    linarith [h.r_hi]
  · rw [hAv]; linarith [hc.A_lo]
  · rw [hAv]; linarith [hc.A_hi]
  · have h6 : siteRep P H sg (preconvertSite (H.clock s) sd) = sd.a := by
      rw [h.rep hk]; unfold siteRep; rw [hck]
    rw [h6]
    have hsq := Real.mul_self_sqrt ht.le
    have h7 := Real.sqrt_nonneg (H.clock s)
    have h8 : 5 / 2 * R * Real.sqrt (H.clock s) ≤ 1 := hc.a
    calc _ ≤ 5 / 2 * (R * H.clock s) := h3
      _ = (5 / 2 * R * Real.sqrt (H.clock s)) * Real.sqrt (H.clock s) := by
          linear_combination (-(5 / 2 * R)) * hsq
      _ ≤ 1 * Real.sqrt (H.clock s) := mul_le_mul_of_nonneg_right h8 h7
      _ ≤ (C0 + 1) * Real.sqrt (H.clock s) := mul_le_mul_of_nonneg_right (by linarith) h7

/-- **Entry coordinates of the trial**, for every configuration, accumulator state and sign map. -/
theorem entryCoord_init {R η C0 : ℝ} {σ₀ : Torus3D H.L → Bool} {st0 : GlobalStageState H.L}
    {mass0 : Torus3D H.L → ℝ} (hC0 : 0 ≤ C0) (hc : ConvSmall T R η)
    (h : EntrySites T R η C0 σ₀ st0 mass0) :
    EntryCoord T η (C0 + 1) σ₀ (preSiteM T st0 mass0) (preMass st0 mass0) := by
  have hη := hc.eta
  have hmass : ∀ v, (st0.site v).kind ≠ .terminal → preMass st0 mass0 v = mass0 v := fun v hv => by
    unfold preMass
    rw [ite_eq_left (by simpa [GlobalStageState.activeSet] using hv)]
  have hnt : ∀ v, (preSiteM T st0 mass0 v).kind ≠ .terminal → (st0.site v).kind ≠ .terminal :=
    fun v hv h' => hv ((preSiteM_terminal T st0 mass0 v).mpr h')
  have hslot : ∀ v ∈ T.preconvSet st0, v ∈ T.slotList := fun v hv => by
    unfold TileConfig.preconvSet at hv
    split_ifs at hv <;> exact List.mem_toFinset.mp (Finset.mem_inter.mp hv).1
  refine ⟨fun v hv => ?_, fun v hvs hv => ?_⟩
  · have hv0 := hnt v hv
    have h0 := h.site v hv0
    rw [hmass v hv0]
    have hkeep := h0.mono (cr' := P.c_r + η) (Cr' := P.C_r - η) (cA' := P.c_A + η)
      (CA' := P.C_A - η) (C0' := C0 + 1) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    unfold preSiteM
    split_ifs with hp
    · have hm := (h.slot v (hslot v hp) hv0).1
      by_cases hk : (st0.site v).kind = .coupled
      · rw [hm] at h0 ⊢
        rw [one_mul]
        exact siteOK_preconvert T.hs_lt hc h0 hC0 hk (h.stored v hk)
      · rw [preconvertSite_of_ne _ _ hk]; exact hkeep
    · exact hkeep
  · have hv0 := hnt v hv
    obtain ⟨h1, h2⟩ := h.slot v hvs hv0
    refine ⟨(hmass v hv0).trans h1, ?_⟩
    unfold preSiteM
    split_ifs
    · unfold preconvertSite; split_ifs <;> exact h2
    · exact h2

/-- **Rollback.** Marking sites pending keeps the entry coordinates, with the masses unchanged and
any sign map that agrees with the old one at the sites where a sign is used. The configuration may
change, as long as its slots have not been updated. -/
theorem EntrySites.rollback {T' : TileConfig P H s l} {R η C0 : ℝ}
    {σ₀ σ₁ : Torus3D H.L → Bool} {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}
    (h : EntrySites T R η C0 σ₀ st0 mass0) (S : Finset (Torus3D H.L))
    (hσ : ∀ v, (st0.site v).kind = .coupled ∨ ((st0.site v).kind = .auxiliary ∧
      (st0.site v).pending = false) → σ₁ v = σ₀ v)
    (hslot : ∀ v ∈ T'.slotList, v ∈ T.slotList) :
    EntrySites T' R η C0 σ₁ (markPending st0 S) mass0 := by
  have hdat : ∀ v, (markPending st0 S).site v = st0.site v ∨
      (markPending st0 S).site v = { st0.site v with pending := true } := fun v => by
    unfold GapA.Exec.markPending; dsimp only; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  refine ⟨fun v hv => ?_, fun v hvs hv => ?_, fun v hv => ?_⟩
  · rw [markPending_kind] at hv
    have h0 := h.site v hv
    have hrep : (st0.site v).kind = .coupled → siteRep P H (σ₁ v) (st0.site v) =
        siteRep P H (σ₀ v) (st0.site v) := fun hk => by rw [hσ v (Or.inl hk)]
    rcases hdat v with h' | h'
    · rw [h']
      refine ⟨h0.r_lo, h0.r_hi, h0.A_lo, h0.A_hi, h0.ell_nn, h0.mass_lo, h0.mass_hi, h0.cons,
        fun hk => (h0.rep hk).trans (hrep hk).symm, h0.clock, fun hk hp => ?_⟩
      rw [hσ v (Or.inr ⟨hk, hp⟩)]; exact h0.aux hk hp
    · rw [h']
      exact ⟨h0.r_lo, h0.r_hi, h0.A_lo, h0.A_hi, h0.ell_nn, h0.mass_lo, h0.mass_hi, h0.cons,
        fun hk => (h0.rep hk).trans (hrep hk).symm, h0.clock, fun _ hp => by cases hp⟩
  · rw [markPending_kind] at hv
    have h1 := h.slot v (hslot v hvs) hv
    rcases hdat v with h' | h' <;> rw [h'] <;> exact h1
  · rw [markPending_kind] at hv
    have h1 := h.stored v hv
    rcases hdat v with h' | h' <;> rw [h'] <;> exact h1

/-! ## Matrix facts and rows -/

/-- The two descriptions of a tile state as a mass state agree. -/
lemma ofExec_eq_msOf {st : TileExecState P H T}
    (hm : ∀ i, i ∉ st.curSt.activeSet → st.portMass i = 0) : ofExec T st = msOf st := by
  unfold ofExec ofAcc msOf
  congr 1
  funext i
  split_ifs with hi
  · rfl
  · exact (hm i hi).symm

variable {K : RowConst} {Rc : RunConst} {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}

lemma init_mass_term (σ₀ : Torus3D H.L → Bool) (i : Torus3D H.L)
    (hi : i ∉ (initTileExecStateM T st0 mass0 σ₀).curSt.activeSet) :
    (initTileExecStateM T st0 mass0 σ₀).portMass i = 0 := by
  rw [init_act] at hi
  rw [initM_portMass, ite_eq_right hi]

/-- **Matrix facts at entry.** -/
theorem matCore_init (hL : 3 ≤ H.L) (hE : EntryOK K Rc T.t st0 mass0) (σ₀ : Torus3D H.L → Bool) :
    MatCore (initTileExecStateM T st0 mass0 σ₀) := by
  have hx := init_execOK hE σ₀
  have hmt := init_mass_term (T := T) (st0 := st0) (mass0 := mass0) σ₀
  refine ⟨hx.hHG, ?_, hx.hsqA, fun i => ?_, hmt⟩
  · have h1 : (msOf (initTileExecStateM T st0 mass0 σ₀)).res =
        (initTileExecStateM T st0 mass0 σ₀).fullG := Matrix.inv_eq_right_inv hx.hHG
    rw [← h1]
    ext i j
    exact MassState.res_symm hL _ j i
  · rw [initM_portMass]
    split_ifs with hi
    · exact (hE.mass_pos i hi).1.le
    · exact le_rfl

/-- The full inverse at entry is the one before the preconversion. -/
lemma fullG_init (hE : EntryOK K Rc T.t st0 mass0) (σ₀ : Torus3D H.L → Bool) :
    (initTileExecStateM T st0 mass0 σ₀).fullG = (ofAcc T.t st0 mass0).res := by
  rw [← init_res hE σ₀, ofExec_res (init_execOK hE σ₀).hHG]

/-- Caps of the rows before the preconversion. -/
structure RowsBefore (T : TileConfig P H s l) (C_e : ℝ) (M : MassState H.L) : Prop where
  U : ∀ i ∈ M.act, ‖M.U i‖ ≤ C_e * T.t ^ Freedman.aStarPar
  H4 : ∀ i ∈ M.act, M.H4 i ≤ C_e * T.Hscale
  S_test : ∀ i ∈ T.Q_test, i ∈ M.act → M.S2 i ≤ 2 * T.t ^ (T.rExp - P.d_col)
  S_strip : ∀ i ∈ M.act, i ∉ T.Q_test →
    (∃ x ∈ T.Q_test, (ResetGeom.torusLinfDist H.L i x : ℝ) ≤ T.t ^ (-3 : ℝ)) →
    M.S2 i ≤ C_e * T.M0
  W : ∀ i ∈ M.act, ∀ j ∈ M.act, i ≠ j → wt i j * M.W i j ≤ C_e

/-- The preconversion errors are below the caps. -/
structure ConvErrSmall (K : RowConst) (Rc : RunConst) (T : TileConfig P H s l) : Prop where
  U : Rc.convErrU K ≤ T.t ^ Freedman.aStarPar
  H4 : Rc.convErrH ≤ T.Hscale
  S2 : Rc.convErrS K ≤ T.M0
  W : Rc.convErrW ≤ 1

/-- **Row caps after the preconversion.** -/
theorem entryRows_init {C_e : ℝ} (hL : 3 ≤ H.L) (hE : EntryOK K Rc T.t st0 mass0)
    (σ₀ : Torus3D H.L → Bool) (hs : ConvErrSmall K Rc T)
    (h : RowsBefore T C_e (ofAcc T.t st0 mass0)) :
    EntryRows T (C_e + 1) (initTileExecStateM T st0 mass0 σ₀) := by
  set b := initTileExecStateM T st0 mass0 σ₀ with hb
  have hm : MatCore b := matCore_init hL hE σ₀
  have hC := init_convStep (T := T) hE σ₀
  rw [ofExec_eq_msOf hm.mass_term] at hC
  have hact : b.curSt.activeSet = (ofAcc T.t st0 mass0).act := by
    rw [ofAcc_act]; exact init_act _ _ _ _
  have hΛ : ∀ i ∈ (ofAcc T.t st0 mass0).act, ‖(ofAcc T.t st0 mass0).U i‖ ≤ Rc.Λ := fun i hi =>
    hE.lag_le i (by rwa [ofAcc_act] at hi)
  have hM0 : T.M0 ≤ T.t ^ (T.rExp - P.d_col) :=
    Real.rpow_le_rpow_of_exponent_ge T.t_pos T.t_le_one (by linarith [P.hd_col_pos])
  have hdef : ∀ i ∈ (ofAcc T.t st0 mass0).act,
      (msOf b).S2 i ≤ (ofAcc T.t st0 mass0).S2 i + Rc.convErrS K := fun i hi => by
    have hF := rowF_le hL hE.unit K.hc (by rw [show (ofAcc T.t st0 mass0).t = T.t from rfl]
                                           exact T.t_pos.le) K.hMA
      (fun j hj => (hE.coord j hj).1) (fun j hj => (hE.coord j hj).2.2) hi
      (hE.green_le i (by rwa [ofAcc_act] at hi))
    have h1 := hC.defect T.t_pos.le hΛ Rc.Λ_nn hi hF
    have h2 : (ofAcc T.t st0 mass0).t = K.t := hE.t_eq
    rw [h2] at h1
    exact h1
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hq hi => ?_, fun i hi hq hx => ?_,
    fun i hi j hj hij => ?_⟩
  · rw [← msOf_U hm]
    rw [hact] at hi
    have h1 : ‖(msOf b).U i‖ ≤ ‖(ofAcc T.t st0 mass0).U i‖ + Rc.convErrU K := hC.lag hΛ hi
    linarith [h.U i hi, hs.U]
  · rw [← msOf_H4 hm hi]
    rw [hact] at hi
    have h1 : (msOf b).H4 i ≤ (ofAcc T.t st0 mass0).H4 i + Rc.convErrH :=
      hC.fourth hi (hE.fourth_le i (by rwa [ofAcc_act] at hi))
    linarith [h.H4 i hi, hs.H4]
  · rw [← msOf_S2 hm hi]
    rw [hact] at hi
    linarith [hdef i hi, h.S_test i hq hi, hs.S2]
  · rw [← msOf_S2 hm hi]
    rw [hact] at hi
    linarith [hdef i hi, h.S_strip i hi hq hx, hs.S2]
  · rw [← msOf_W hm hi hj hij]
    rw [hact] at hi hj
    have h1 : wt i j * (msOf b).W i j ≤ wt i j * (ofAcc T.t st0 mass0).W i j + Rc.convErrW :=
      hC.pair hi hj (hE.pair_le i (by rwa [ofAcc_act] at hi) j (by rwa [ofAcc_act] at hj) hij)
    change wt i j * _ ≤ _
    linarith [h.W i hi j hj hij, hs.W]

end

end Anderson3D.OrdinaryTile.GapAPre
