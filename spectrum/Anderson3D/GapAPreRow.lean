import Anderson3D.GapAPreRec

/-!
# Part A, prestates: a real tile run gives the row step

* `diag_change_le`: change of the diagonal of any site between tile entry and an unstopped prefix.
* `RowFits`: the constants `RowConst` are large enough for the tile.
* `rowStep_run`: the data `RowStep` of the row lemmas, from tile entry to ANY unstopped prefix, with
  `S = K_0 ∩ active sites at entry` and `Q = Q_test`. The four allowances are the stop thresholds.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open Anderson3D.GapALegal
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- The energy does not change. -/
lemma E_step {A_pass : ℝ} {st st' : TileExecState P H T} (hsh : StepShape A_pass st st') :
    st'.curSt.E = st.curSt.E := by
  cases hsh with
  | skip i sl rc hsl hact h => subst h; rfl
  | aux x ξ rc hx hk ha h => subst h; rfl
  | cpl x f rc hx hk ha h => subst h; rfl
  | casc x fin rc far hx hk ha hlate hab h => subst h; rfl

theorem E_prefix {A_pass : ℝ} (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (ω : TileOmega P H T) (k : ℕ)
    (hnd : ∀ j ≤ k, (runTilePrefixM T st0 mass0 σ₀ A_pass j ω).remSlots.Nodup)
    (hstop : (runTilePrefixM T st0 mass0 σ₀ A_pass k ω).stopped = false) :
    (runTilePrefixM T st0 mass0 σ₀ A_pass k ω).curSt.E =
      (initTileExecStateM T st0 mass0 σ₀).curSt.E := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs := stepTileExec_stopped_false_of_succ T A_pass ω
      (runTilePrefixM T st0 mass0 σ₀ A_pass k ω) hstop
    exact (E_step (stepShape_of_unstopped A_pass ω _ (hnd k (by omega)) hstop)).trans
      (ih (fun j hj => hnd j (by omega)) hs)

/-- Diagonal of a non-terminal site. -/
lemma physDiag_act {st : TileExecState P H T} {v : Torus3D H.L}
    (h : (st.curSt.site v).kind ≠ .terminal) :
    tilePhysDiag T st v = ((st.curSt.site v).a : ℂ) -
      ((st.portMass v * T.t : ℝ) : ℂ) * (st.curSt.site v).rExact := by
  unfold tilePhysDiag
  cases hk : (st.curSt.site v).kind with
  | terminal => exact absurd hk h
  | coupled => rfl
  | auxiliary => rfl

lemma physDiag_term {st : TileExecState P H T} {v : Torus3D H.L}
    (h : (st.curSt.site v).kind = .terminal) :
    tilePhysDiag T st v = ((st.curSt.site v).a : ℂ) := by
  unfold tilePhysDiag; rw [h]

/-- A damping term is `O(√t)`. -/
lemma damp_le {cr cA CA C1 : ℝ} {sg : Bool} {sd : SiteData} {m : ℝ} (T : TileConfig P H s l)
    (h : SiteOK P H s cr P.C_r cA CA C1 sg sd m) :
    ‖((m * T.t : ℝ) : ℂ) * sd.rExact‖ ≤ P.C_r * Real.sqrt T.t := by
  have hm0 : 0 ≤ m := P.hq0.le.trans h.mass_lo
  rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg hm0 T.t_pos.le), mul_comm]
  refine mul_le_mul h.r_hi ?_ (mul_nonneg hm0 T.t_pos.le) (C_r_pos P).le
  exact (mul_le_of_le_one_left T.t_pos.le h.mass_hi).trans (t_le_sqrt T)

/-- The state `b` is the entry state described by `pre`, `m0`, `σ₀`. -/
structure IsEntry (σ₀ : Torus3D H.L → Bool) (pre : Torus3D H.L → SiteData) (m0 : Torus3D H.L → ℝ)
    (b : TileExecState P H T) : Prop where
  site : ∀ v, b.curSt.site v = pre v
  mass : ∀ v, b.portMass v = m0 v
  sign : ∀ v, b.savedSign v = σ₀ v

/-- A site whose data at the prefix differ from the entry data is an active site of `K_0`. -/
lemma edited_mem {σ₀ : Torus3D H.L → Bool} {ω : TileOmega P H T}
    {pre : Torus3D H.L → SiteData} {m0 : Torus3D H.L → ℝ} {b st : TileExecState P H T}
    (hb : IsEntry σ₀ pre m0 b) (h : StInv T σ₀ ω pre m0 st)
    {v : Torus3D H.L} (hv : ¬ (v ∈ T.K_0 ∧ v ∈ b.curSt.activeSet)) :
    st.curSt.site v = b.curSt.site v ∧ st.portMass v = b.portMass v := by
  rw [hb.site, hb.mass]
  have hS := h.1.site v
  have hact : (pre v).kind ≠ .terminal → v ∈ b.curSt.activeSet := fun h' =>
    mem_active_of_ne (by rw [hb.site]; exact h')
  revert hS
  generalize st.curSt.site v = cur
  generalize st.portMass v = pm
  intro hS
  cases hS with
  | keep hkeep => exact ⟨rfl, rfl⟩
  | coup hs hr hk hrev =>
    exact absurd ⟨T.hslots_sub_K0 (List.mem_toFinset.mpr hs), hact (by rw [hk]; decide)⟩ hv
  | aux hs hr hk ξ =>
    exact absurd ⟨T.hslots_sub_K0 (List.mem_toFinset.mpr hs), hact (by rw [hk]; decide)⟩ hv
  | term x hx hrev hd hk hp sd h1 h2 h3 =>
    exact absurd ⟨(T.hU_cascade_closed x (List.mem_toFinset.mpr hx) v hd).2, hact hk⟩ hv

/-- **Change of the diagonal from tile entry to any prefix without alarm**, whatever the replies. -/
theorem diag_change_le {η C0 : ℝ} {σ₀ : Torus3D H.L → Bool} {ω : TileOmega P H T}
    {pre : Torus3D H.L → SiteData} {m0 : Torus3D H.L → ℝ} {b st : TileExecState P H T}
    (hC0 : 0 ≤ C0) (hcs : CoordSmall P H η) (hent : EntryCoord T η C0 σ₀ pre m0)
    (hb : IsEntry σ₀ pre m0 b) (h : StInv T σ₀ ω pre m0 st) (v : Torus3D H.L) :
    ‖tilePhysDiag T st v - tilePhysDiag T b v‖ ≤
      2 * H.lam + 2 * cShift P C0 * Real.sqrt T.t := by
  have hst := Real.sqrt_nonneg T.t
  have hlam := lam_nonneg H
  have hCA := C_A_pos P
  have hCr := C_r_pos P
  have hη := hcs.eta
  have hc : 0 ≤ cShift P C0 := by unfold cShift cAux; linarith
  have hpos : 0 ≤ 2 * H.lam + 2 * cShift P C0 * Real.sqrt T.t := by positivity
  have hent' : ∀ w, (pre w).kind ≠ .terminal →
      SiteOK P H s P.c_r P.C_r P.c_A P.C_A C0 (σ₀ w) (pre w) (m0 w) := fun w hw =>
    (hent.site w hw).mono (by linarith) (by linarith) (by linarith) (by linarith) le_rfl
  have hdiff : ∀ {sd sd' : SiteData} {m m' : ℝ} {x : ℝ},
      ‖((m * T.t : ℝ) : ℂ) * sd.rExact‖ ≤ P.C_r * Real.sqrt T.t →
      ‖((m' * T.t : ℝ) : ℂ) * sd'.rExact‖ ≤ P.C_r * Real.sqrt T.t → |sd'.a - sd.a| ≤ x →
      ‖((sd'.a : ℂ) - ((m' * T.t : ℝ) : ℂ) * sd'.rExact) -
        ((sd.a : ℂ) - ((m * T.t : ℝ) : ℂ) * sd.rExact)‖ ≤ x + 2 * P.C_r * Real.sqrt T.t := by
    intro sd sd' m m' x h1 h2 h3
    rw [show ((sd'.a : ℂ) - ((m' * T.t : ℝ) : ℂ) * sd'.rExact) -
        ((sd.a : ℂ) - ((m * T.t : ℝ) : ℂ) * sd.rExact) = ((sd'.a - sd.a : ℝ) : ℂ) +
        (((m * T.t : ℝ) : ℂ) * sd.rExact - ((m' * T.t : ℝ) : ℂ) * sd'.rExact) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have := norm_sub_le (((m * T.t : ℝ) : ℂ) * sd.rExact) (((m' * T.t : ℝ) : ℂ) * sd'.rExact)
    linarith
  have hS := h.1.site v
  by_cases hnt : (st.curSt.site v).kind = .terminal
  · rw [physDiag_term hnt]
    revert hS hnt
    generalize st.curSt.site v = cur
    generalize st.portMass v = pm
    intro hS hnt
    cases hS with
    | keep hkeep =>
      rw [physDiag_term (by rw [hb.site]; exact hnt), hb.site, sub_self, norm_zero]; exact hpos
    | coup hs hr hk hrev =>
      exact absurd (show (pre v).kind = .terminal from hnt) (by rw [hk]; decide)
    | aux hs hr hk ξ => exact absurd (show (pre v).kind = .terminal from hnt) (by rw [hk]; decide)
    | term x hx hrev hd hk hp sd h1 h2 h3 =>
      have hok : SiteOK P H s P.c_r P.C_r P.c_A P.C_A C0 (b.savedSign v) (b.curSt.site v)
          (b.portMass v) := by rw [hb.sign, hb.site, hb.mass]; exact hent' v hk
      have h4 := install_shift_le hok hC0 (by rw [hb.site]; exact hk)
        (fun _ => by rw [hb.site]; exact hp) (omegaFinalSign T σ₀ ω v)
      rw [h3]
      refine h4.trans ?_
      have h5 : (if omegaFinalSign T σ₀ ω v = b.savedSign v then 0 else 2 * H.lam) ≤
          2 * H.lam := by split_ifs <;> linarith
      have h6 : (C0 + 1 + P.C_r) * Real.sqrt T.t ≤ 2 * cShift P C0 * Real.sqrt T.t :=
        mul_le_mul_of_nonneg_right (by unfold cShift cAux; linarith) hst
      linarith
  · have hpn := hS.pre_nonterm hnt
    have h1 := siteOK_of_stInv hcs hent h v hnt
    have hd1 := damp_le T h1
    have hd0 := damp_le T (hent' v hpn)
    rw [physDiag_act hnt, physDiag_act (by rw [hb.site]; exact hpn), hb.site, hb.mass]
    have hx : |(st.curSt.site v).a - (pre v).a| ≤ 2 * H.lam + P.C_A * Real.sqrt T.t := by
      revert hS hnt
      clear h1 hd1
      generalize st.curSt.site v = cur
      generalize st.portMass v = pm
      intro hS hnt
      cases hS with
      | keep hkeep => rw [sub_self, abs_zero]; positivity
      | coup hs hr hk hrev =>
        have h2 := abs_coupled_delta_le T.hs_lt ((hent' v hpn).rep hk) (hent.slot v hs hpn).2
          (σ₀ v) (omegaNextFlip T ω v)
        have h3 : (coupUpd P H s (pre v) (σ₀ v) (omegaNextFlip T ω v)).a - (pre v).a =
          (coupledSlotUpdate P H s (pre v) (σ₀ v) (omegaNextFlip T ω v)).2.2.1 := rfl
        rw [h3]
        have : 0 ≤ P.C_A * Real.sqrt T.t := by positivity
        linarith
      | aux hs hr hk ξ =>
        have hell := (hent' v hpn).ell_bounds hk
        have h3 : (auxUpd P T.t (pre v) ξ).a - (pre v).a =
            Anderson3D.signVal ξ * (pre v).ℓ * Real.sqrt (P.w * T.t) := by
          unfold auxUpd auxSlotUpdate; ring
        have hw1 : P.w ≤ 1 := by unfold ScaleParams.w; linarith [P.hq0]
        have hwt : Real.sqrt (P.w * T.t) ≤ Real.sqrt T.t :=
          Real.sqrt_le_sqrt (mul_le_of_le_one_left T.t_pos.le hw1)
        rw [h3, abs_mul, abs_mul, abs_signVal, one_mul, abs_of_nonneg (P.hcA_pos.le.trans hell.1),
          abs_of_nonneg (Real.sqrt_nonneg _)]
        have := mul_le_mul hell.2 hwt (Real.sqrt_nonneg _) hCA.le
        linarith
      | term x hx hrev hd hk hp sd h1 h2 h3 => exact absurd h1 hnt
    refine (hdiff hd0 hd1 hx).trans ?_
    have h6 : (P.C_A + 2 * P.C_r) * Real.sqrt T.t ≤ 2 * cShift P C0 * Real.sqrt T.t :=
      mul_le_mul_of_nonneg_right (by unfold cShift cAux; linarith) hst
    linarith

/-- The row constants are large enough for the tile. -/
structure RowFits (K : RowConst) (T : TileConfig P H s l) (A_pass C0 : ℝ) : Prop where
  t_eq : K.t = T.t
  c_le : K.c ≤ P.q * T.t * P.c_r
  MA : P.C_A ≤ K.M_A
  rho : P.C_r ≤ K.C_ρ
  rho' : P.C_r / P.c_A ≤ K.C_ρ
  BD : 2 * H.lam + 2 * cShift P C0 * Real.sqrt T.t ≤ K.B_D
  Aout : 2 * A_pass ≤ K.A_out
  N : (T.K_0.card : ℝ) ≤ K.N
  diam : ∀ a ∈ T.K_0, ∀ b ∈ T.K_0, dR a b ≤ K.Δ

/-- Coordinate caps of the row lemmas at one active site. -/
lemma coord_of_siteOK {K : RowConst} {A_pass C0 C1 : ℝ} (hK : RowFits K T A_pass C0)
    {st : TileExecState P H T} {v : Torus3D H.L}
    (h : SiteOK P H s P.c_r P.C_r P.c_A P.C_A C1 (st.savedSign v) (st.curSt.site v) (st.portMass v)) :
    ‖(msOf st).A v‖ ≤ K.M_A ∧ ‖(msOf st).rho v‖ ≤ K.C_ρ ∧
      K.c ≤ (msOf st).mass v * (msOf st).t * ((msOf st).site v).rExact.im := by
  refine ⟨h.A_hi.trans hK.MA, ?_, ?_⟩
  · change ‖(if (st.curSt.site v).kind = .coupled then (st.curSt.site v).rExact
      else (st.curSt.site v).rExact / ((st.curSt.site v).ℓ : ℂ))‖ ≤ _
    split_ifs with hk
    · exact h.r_hi.trans hK.rho
    · have hl : P.c_A ≤ ‖((st.curSt.site v).ℓ : ℂ)‖ := by
        have := h.A_lo
        unfold siteAv at this; rwa [ite_eq_right hk] at this
      rw [norm_div]
      exact (div_le_div₀ (C_r_pos P).le h.r_hi P.hcA_pos hl).trans hK.rho'
  · change K.c ≤ st.portMass v * T.t * (st.curSt.site v).rExact.im
    refine hK.c_le.trans (mul_le_mul (mul_le_mul_of_nonneg_right h.mass_lo T.t_pos.le) h.r_lo
      P.hcr_pos.le (mul_nonneg (P.hq0.le.trans h.mass_lo) T.t_pos.le))

lemma coordOK_state {K : RowConst} {A_pass C0 C1 : ℝ} (hK : RowFits K T A_pass C0)
    {st : TileExecState P H T}
    (h : ∀ v, (st.curSt.site v).kind ≠ .terminal →
      SiteOK P H s P.c_r P.C_r P.c_A P.C_A C1 (st.savedSign v) (st.curSt.site v) (st.portMass v)) :
    CoordOK K (msOf st) := fun v hv => coord_of_siteOK hK (h v (MassState.mem_act.1 hv))

/-- Sites edited by the tile: the active sites of `K_0` at entry. -/
def editS (b : TileExecState P H T) : Finset (Torus3D H.L) := T.K_0 ∩ b.curSt.activeSet

/-- **The row step of a real tile run**, from entry `b` to any unstopped prefix `st`. The tested
rows are controlled by the stopping rule alone. -/
theorem rowStep_run {K : RowConst} {η C0 A_pass : ℝ} {σ₀ : Torus3D H.L → Bool} {ω : TileOmega P H T}
    {pre : Torus3D H.L → SiteData} {m0 : Torus3D H.L → ℝ} {b st : TileExecState P H T}
    (hC0 : 0 ≤ C0) (hcs : CoordSmall P H η) (hent : EntryCoord T η C0 σ₀ pre m0)
    (hK : RowFits K T A_pass C0) (hKQ : T.K_0 ⊆ T.Q_test)
    (hb : IsEntry σ₀ pre m0 b) (hbm : MatCore b) (h : PreFacts T A_pass σ₀ ω pre m0 st)
    (hE : st.curSt.E = b.curSt.E) (hr : RecTel b st) (hc : StopCaps st) :
    RowStep K (msOf b) (msOf st) (editS b) T.Q_test ((1 / 4 : ℝ) * T.t ^ Freedman.sPar)
      ((1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4)) (T.t ^ (T.rExp - P.d_col / 2))
      ((1 / 4 : ℝ) * T.t ^ Freedman.sPar) where
  E_eq := hE
  t_eq := rfl
  S_sub := Finset.inter_subset_left.trans hKQ
  S_act := Finset.inter_subset_right
  off i hi := by
    obtain ⟨h1, h2⟩ := edited_mem hb h.sites (v := i) (fun h' => hi (Finset.mem_inter.mpr h'))
    refine ⟨?_, h2⟩
    change MassState.CoreEq (st.curSt.site i) (b.curSt.site i)
    rw [h1]; exact MassState.CoreEq.refl _
  diag_change i _ := (diag_change_le hC0 hcs hent hb h.sites i).trans hK.BD
  passive a ha c hc' := by
    have hpn : ∀ v ∈ editS b, (pre v).kind ≠ .terminal := fun v hv => by
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
      rwa [hb.site] at h1
    rw [msOf_res h.mat]
    exact (h.passive a (Finset.mem_inter.mp ha).1 (hpn a ha) c (Finset.mem_inter.mp hc').1
      (hpn c hc')).1.trans hK.Aout
  coord i _ hi := coord_of_siteOK hK (siteOK_of_stInv hcs hent h.sites i (MassState.mem_act.1 hi))
  card := (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left :
    ((editS b).card : ℝ) ≤ T.K_0.card).trans hK.N
  diam a ha c hc' := hK.diam a (Finset.mem_inter.mp ha).1 c (Finset.mem_inter.mp hc').1
  lag i hi hia := by
    have h1 := hc.U i hi
    rw [hr.U i hia] at h1
    rw [msOf_U h.mat, msOf_U hbm]
    linarith [norm_sub_norm_le (tileDiagU T st i) (tileDiagU T b i)]
  fourth i hi hia := by
    have h1 := (abs_le.mp (hc.H4 i hi)).2
    rw [hr.H4 i hia] at h1
    rw [msOf_H4 h.mat hia, msOf_H4 hbm (hr.act hia)]
    linarith
  defect i hi hia := by
    have h1 := hc.S2 i hi
    rw [hr.S2 i hia] at h1
    rw [msOf_S2 h.mat hia, msOf_S2 hbm (hr.act hia)]
    linarith
  pair i hi j hj hia hja hij := by
    have h1 := hc.W i hi j hj
    rw [hr.W i hia j hja, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    rw [msOf_W h.mat hia hja hij, msOf_W hbm (hr.act hia) (hr.act hja) hij]
    have hw : torusSpatialWeight H.L i j = wt i j := rfl
    rw [hw, abs_of_nonneg (wt_nonneg i j)] at h1
    have h2 := mul_le_mul_of_nonneg_left
      (norm_sub_norm_le (tilePhysW T st i j) (tilePhysW T b i j)) (wt_nonneg i j)
    linarith

end

end Anderson3D.OrdinaryTile.GapAPre
