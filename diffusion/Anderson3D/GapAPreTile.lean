import Anderson3D.GapAPreTileRows
import Anderson3D.GapALegalRowCut
import Anderson3D.GapTransHyp

/-!
# Part A, prefix legality: the entry facts at a tile of the concrete schedule

* `StageIn`: smallness and the data of the entering buffer of one stage.
* `BeforeIn`: what is known about the tiles before position `j`: truth of the reads, soundness and a
  committed retry at positions `i < j`. Nothing is asked at position `j` or later.
* `TileEntry`: the facts at the entry of one trial.
* **`tileEntry_main`**, **`tileEntry_retry`**: these facts for the first trial of tile `j`, and for the
  all-auxiliary trial from the rollback of tile `j`. No sign of a reply is used.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapALegalForm Anderson3D.GapAJoin Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.Multiscale AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ### Conclusions -/

/-- **Entry facts of one trial** with configuration `T`, entering state `st1`, masses `m`, signs `σ₀`.
`X` bounds the field at the auxiliary sites. -/
structure TileEntry {s l : ℕ} (T : TileConfig P H s l) (K : RowConst) (Rc : RunConst)
    (A_pass Rv η X : ℝ) (σ₀ : Torus3D H.L → Bool) (st1 : GlobalStageState H.L)
    (m : Torus3D H.L → ℝ) : Prop where
  fits : TileFits T K Rc A_pass (P.C_A + 2) Rv η
  geom : TileGeom T
  data : EntryData T K Rc A_pass (P.C_A + 2) Rv η (cRows P) σ₀ st1 m
  masses : ∀ x ∈ st1.activeSet, m x = 1 ∨ m x = P.q
  slot : ∀ v ∈ T.slotList, (preSiteM T st1 m v).kind = .coupled →
    T.allAux = false ∧ (preSiteM T st1 m v).pending = false
  vol : ∀ C_pre : ℝ, 11 ≤ C_pre →
    (H.L : ℝ) ^ 3 / C_pre + (T.K_0.card : ℝ) ≤ (st1.activeSet.card : ℝ)
  met0 : MetricOK K.b (initTileExecStateM T st1 m σ₀ : TileExecState P H T)
  met : ∀ (ω : TileOmega P H T) (k : ℕ),
    (runTileFreeM T st1 m σ₀ A_pass k ω).spatialAlarm = false →
      MetricOK K.b (runTileFreeM T st1 m σ₀ A_pass k ω)
  aux : ∀ v, (preSiteM T st1 m v).kind = .auxiliary → |(preSiteM T st1 m v).a| ≤ X
  /-- Weighted defect of the tested rows at entry. -/
  defect : ∀ i ∈ T.Q_test, i ∈ (initTileExecStateM T st1 m σ₀).curSt.activeSet →
    TrialUpdates.weightedDefectS (tilePhysH T (initTileExecStateM T st1 m σ₀))
      (tileDiagU T (initTileExecStateM T st1 m σ₀)) i ≤ 2 * T.M0

section Conclusions

variable {s l : ℕ} {T : TileConfig P H s l} {K : RowConst} {Rc : RunConst} {A_pass Rv η X : ℝ}
  {σ₀ : Torus3D H.L → Bool} {st1 : GlobalStageState H.L} {m : Torus3D H.L → ℝ}

theorem TileEntry.coord (h : TileEntry T K Rc A_pass Rv η X σ₀ st1 m) :
    EntryCoord T η (P.C_A + 2 + 1) σ₀ (preSiteM T st1 m) (preMass st1 m) :=
  entryCoord_init h.fits.C0_nn h.fits.conv h.data.sites

/-- Lag at entry. -/
theorem TileEntry.lag (h : TileEntry T K Rc A_pass Rv η X σ₀ st1 m) :
    ∀ i ∈ (initTileExecStateM T st1 m σ₀ : TileExecState P H T).curSt.activeSet,
      ‖tileDiagU T (initTileExecStateM T st1 m σ₀) i‖ ≤ (cRows P + 1) * T.t ^ Freedman.aStarPar :=
  (entryRows_init (by have := h.fits.L_big; omega) h.data.ok σ₀ h.fits.convErr h.data.rows).U

/-- Passive caps at entry over the sites active at entry. -/
theorem TileEntry.cap (h : TileEntry T K Rc A_pass Rv η X σ₀ st1 m) :
    ∀ i ∈ passSet T st1, ∀ j ∈ passSet T st1,
      ‖(initTileExecStateM T st1 m σ₀ : TileExecState P H T).fullG i j‖ ≤ 3 / 2 * A_pass ∧
      torusSpatialWeight H.L i j *
        ‖(initTileExecStateM T st1 m σ₀ : TileExecState P H T).fullG i j‖ ≤ 3 / 2 * A_pass := by
  intro i hi j hj
  have h1 := entry_pass h.data.ok h.fits.A_diag h.fits.A_pair (Finset.mem_inter.mp hi).2
    (Finset.mem_inter.mp hj).2
  have h2 := h.fits.A_ge
  rw [fullG_init h.data.ok σ₀]
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

end Conclusions

/-! ### Transport to a state with the same matrix data -/

lemma RowsBefore.same {s l : ℕ} {T : TileConfig P H s l} {C_e : ℝ} {M N : MassState H.L}
    (h : RowsBefore T C_e M) (e : M.Same N) : RowsBefore T C_e N := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e.act_eq, e.U_eq']; exact h.U
  · rw [e.act_eq, e.H4_eq]; exact h.H4
  · rw [e.act_eq, e.S2_eq]; exact h.S_test
  · rw [e.act_eq, e.S2_eq]; exact h.S_strip
  · rw [e.act_eq, e.W_eq]; exact h.W

/-- Weighted defect after the preconversion. -/
theorem defect_init {s l : ℕ} {T : TileConfig P H s l} {K : RowConst} {Rc : RunConst}
    {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ} (hL : 3 ≤ H.L)
    (hE : EntryOK K Rc T.t st0 mass0) (σ₀ : Torus3D H.L → Bool) (hs : ConvErrSmall K Rc T)
    (h : ∀ i ∈ T.Q_test, i ∈ (ofAcc T.t st0 mass0).act → (ofAcc T.t st0 mass0).S2 i ≤ T.M0) :
    ∀ i ∈ T.Q_test, i ∈ (initTileExecStateM T st0 mass0 σ₀).curSt.activeSet →
      TrialUpdates.weightedDefectS (tilePhysH T (initTileExecStateM T st0 mass0 σ₀))
        (tileDiagU T (initTileExecStateM T st0 mass0 σ₀)) i ≤ 2 * T.M0 := by
  intro i hq hi
  set b := initTileExecStateM T st0 mass0 σ₀ with hb
  have hm : MatCore b := matCore_init hL hE σ₀
  have hC := init_convStep (T := T) hE σ₀
  rw [ofExec_eq_msOf hm.mass_term] at hC
  rw [← msOf_S2 hm hi]
  have hi1 : i ∈ st0.activeSet := by rw [← init_act T st0 mass0 σ₀]; exact hi
  have hi2 : i ∈ (ofAcc T.t st0 mass0).act := by rw [ofAcc_act]; exact hi1
  have hF := rowF_le hL hE.unit K.hc (by rw [show (ofAcc T.t st0 mass0).t = T.t from rfl]
                                         exact T.t_pos.le) K.hMA
    (fun j hj => (hE.coord j hj).1) (fun j hj => (hE.coord j hj).2.2) hi2 (hE.green_le i hi1)
  have h1 := hC.defect T.t_pos.le
    (fun i hi => hE.lag_le i (by rwa [ofAcc_act] at hi)) Rc.Λ_nn hi2 hF
  have h2 : (ofAcc T.t st0 mass0).t = K.t := hE.t_eq
  rw [h2] at h1
  have h3 : (msOf b).S2 i ≤ (ofAcc T.t st0 mass0).S2 i + Rc.convErrS K := h1
  linarith [h i hq hi2, hs.S2]

/-! ### Hypotheses -/

section Concrete

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}

/-- **Data of one stage**: smallness of the clock and of `λ`, and the entering buffer. -/
structure StageIn (I : SchedInp P H) (CD A_pass R₀ Rv η : ℝ) (hC : 0 ≤ schedC I.B) (hCD : 0 ≤ CD)
    (hA0 : 0 ≤ A_pass) (hCsp : 0 ≤ P.C_sp) (s : Fin H.m) (ηs : Torus3D H.L → Bool)
    (st0 : GlobalStageState H.L) : Prop where
  row : RowSmall (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val)
  clock : H.clock s.val ≤ schedTstar I.B
  tile : TileClock P (schedC I.B) A_pass (H.clock s.val)
  A_ge : 1 ≤ A_pass
  A_diag : (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass
  A_pair : (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass
  lam : H.lam ≤ 1
  lam_r : 4 * H.lam * (P.C_r + 1) ≤ 1
  shift : 2 * H.lam + 2 * cShift P (P.C_A + 3) * Real.sqrt (H.clock s.val) ≤ CD
  coord : CoordSmall P H η
  room : SweepRoomSmall P H R₀ Rv
  small : ∀ k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧ ConvSmall (I.cfg s k aux) Rv η ∧
    ConvSmall (I.cfg s k aux) Rv (2 * η)
  legal : LegalStageBoundary P H ηs st0
  stage : st0.stage = s.val
  sites : StageSites P H s.val R₀ η st0

/-- **History before position `j`.** Only the decisions at positions `i < j` occur, apart from
`metric`, which is a statement on the entering state and the geometry (the decisions `d'` are free). -/
structure BeforeIn (F : SeedFam P_priv I pSite) (A_pass : ℝ)
    (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (d : ∀ k, TileDecision (sched F A_pass signOf s) k)
    (st0 : GlobalStageState H.L) (τ τ' hz : Torus3D H.L → Bool) (j : ℕ) : Prop where
  truth : SweepTruth (sched F A_pass signOf s) ω st0 τ τ' hz
  sound : ∀ i (hi : i < (sched F A_pass signOf s).order.length), i < j →
    GapLoc.TileSound (sched F A_pass signOf s) ω (prefixAccM (sched F A_pass signOf s) ω d st0 i)
      (sched F A_pass signOf s).order[i] (d (sched F A_pass signOf s).order[i])
  retry : ∀ i (hi : i < (sched F A_pass signOf s).order.length), i < j →
    (d (sched F A_pass signOf s).order[i]).accept = false →
      (d (sched F A_pass signOf s).order[i]).retry ≠ none
  metric : ∃ (d' : ∀ k, TileDecision (sched F A_pass signOf s) k) (B N : ℕ),
    MetricSweep (sched F A_pass signOf s) ω d' st0 B N

variable {F : SeedFam P_priv I pSite} {A_pass : ℝ}
  {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m}
  {ω : FullOmega H.L H.m PrivCoord PrivVal} {d : ∀ k, TileDecision (sched F A_pass signOf s) k}
  {st0 : GlobalStageState H.L} {τ τ' hz ηs : Torus3D H.L → Bool} {CD R₀ Rv η : ℝ}
  {hC : 0 ≤ schedC I.B} {hCD : 0 ≤ CD} {hA0 : 0 ≤ A_pass} {hCsp : 0 ≤ P.C_sp} {j : ℕ}

theorem BeforeIn.alarm (h : BeforeIn F A_pass signOf s ω d st0 τ τ' hz j) :
    ∀ i (hi : i < (sched F A_pass signOf s).order.length), i < j →
      (d (sched F A_pass signOf s).order[i]).accept = true →
        (mainEndM (sched F A_pass signOf s) ω (prefixAccM (sched F A_pass signOf s) ω d st0 i)
          (sched F A_pass signOf s).order[i]).spatialAlarm = false :=
  fun i hi hij ha => ((h.sound i hi hij).accept_outer ha).no_alarm

theorem BeforeIn.inv (h : BeforeIn F A_pass signOf s ω d st0 τ τ' hz j) :
    ∀ i ≤ j, i ≤ (sched F A_pass signOf s).order.length →
      SwInv (sched F A_pass signOf s) st0 τ τ' hz i (prefixAccM (sched F A_pass signOf s) ω d st0 i) :=
  swInv_before (sched_valid F A_pass signOf s) h.truth h.alarm h.retry

/-- Bound of the field at the auxiliary sites. -/
def xAux (P : ScaleParams) : ℝ := P.M_aux + P.C_A + 3

/-- The common part, for a state `st1` with the sites, the matrix data and the terminals of the
accumulator before tile `j`. -/
theorem tileEntry_common (hS : StageIn I CD A_pass R₀ Rv η hC hCD hA0 hCsp s ηs st0)
    (h : BeforeIn F A_pass signOf s ω d st0 τ τ' hz j)
    (hj : j < (sched F A_pass signOf s).order.length) (aux : Bool) {st1 : GlobalStageState H.L}
    {σ₁ : Torus3D H.L → Bool}
    (hsame : (ofAcc (H.clock s.val) (prefixAccM (sched F A_pass signOf s) ω d st0 j).st
      (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass).Same
        (ofAcc (H.clock s.val) st1 (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass))
    (hok : ∀ {K : RowConst} {Rc : RunConst} {t : ℝ},
      EntryOK K Rc t (prefixAccM (sched F A_pass signOf s) ω d st0 j).st
        (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass →
      EntryOK K Rc t st1 (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass)
    (hsites : ∀ R η C0, EntrySites (I.cfg s (sched F A_pass signOf s).order[j] false) R η C0
        (signOf (prefixAccM (sched F A_pass signOf s) ω d st0 j).st)
        (prefixAccM (sched F A_pass signOf s) ω d st0 j).st
        (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass →
      EntrySites (I.cfg s (sched F A_pass signOf s).order[j] aux) R η C0 σ₁ st1
        (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass)
    (hkind : ∀ v, (st1.site v).kind =
      ((prefixAccM (sched F A_pass signOf s) ω d st0 j).st.site v).kind)
    (ha : ∀ v, (st1.site v).a = ((prefixAccM (sched F A_pass signOf s) ω d st0 j).st.site v).a) :
    TileEntry (I.cfg s (sched F A_pass signOf s).order[j] aux)
      (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
      A_pass Rv η (xAux P) σ₁ st1 (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass := by
  obtain ⟨d', B, N, hM⟩ := h.metric
  obtain ⟨hR, hcut, hSw, hMc⟩ := runInputs_cut F A_pass signOf s ω d st0 (j := j) hS.row hS.clock
    hS.A_ge hS.A_diag hS.A_pair hS.lam hS.lam_r hS.shift hS.coord hS.room hS.small hS.legal hS.stage
    hS.sites h.truth h.retry h.sound hM
  have hj' := hcut j le_rfl hj.le
  have hI := hSw j le_rfl hj.le
  have hV := sched_valid F A_pass signOf s
  set k := (sched F A_pass signOf s).order[j] with hk
  obtain ⟨hs1, hs2, hs3⟩ := hS.small k aux
  have hrun : runM (sched F A_pass signOf s) ω (cutDec d j) st0 j =
      ofAcc (H.clock s.val) (prefixAccM (sched F A_pass signOf s) ω d st0 j).st
        (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass := by
    unfold runM accM; rw [hj']
  have hfit := tileFits_sched (hCsp := hCsp) hS.row hS.tile hS.A_ge hS.A_diag hS.A_pair hS.shift
    hS.coord k aux hs1 hs2
  have hE0 := hR.entry_all j hj.le
  rw [hj'] at hE0
  have hE1 := hok hE0
  have hrows := rowsBefore_sched hS.row hR hS.tile hS.clock hj aux
  rw [hrun] at hrows
  have hsl : ∀ v ∈ (I.cfg s k false).slotList, TodoAt (sched F A_pass signOf s) j v := fun v hv =>
    (todoAt_slot hV hj (List.mem_toFinset.2 hv)).1
  have hsit := hsites _ _ _ (entrySites_of_swInv (I.cfg s k false) (sched F A_pass signOf s) hS.coord
    (hS.small k false).2.2 hS.room hS.sites h.truth.entry hI hsl (signOf _)
    (fun v => h.truth.sign_rule _ v))
  have hact : st1.activeSet = (prefixAccM (sched F A_pass signOf s) ω d st0 j).st.activeSet := by
    ext v; simp only [GlobalStageState.activeSet, Finset.mem_filter, hkind]
  have hterm : st1.terminalSet ⊆
      (prefixAccM (sched F A_pass signOf s) ω (cutDec d j) st0 j).st.terminalSet := by
    rw [hj']; intro v hv
    simp only [GlobalStageState.terminalSet, Finset.mem_filter, hkind] at hv ⊢; exact hv
  exact
    { fits := hfit
      geom := ⟨I.K0_diam s k aux, I.Q0_buffer s k aux⟩
      data := ⟨hsit, hE1, hrows.same hsame⟩
      masses := fun x hx => by
        rw [hact] at hx
        rcases (hI x).mass_cases (by simpa [GlobalStageState.activeSet] using hx) with h1 | h1
        · exact Or.inl h1.2
        · exact Or.inr h1.2
      slot := fun v hv hc => preSiteM_slot v hv hc
      vol := fun C_pre hCp => volume_entry hMc hj (I.cfg s k aux) hS.tile.vol hCp hterm
      met0 := metricOK_entry hMc hj (I.cfg s k aux) hterm _ _
      met := fun ωT i hal => GapTrans.metricOK_free hMc hj (I.cfg s k aux) subset_rfl (hMc.cap k) hterm
        _ _ _ _ ωT hal
      aux := fun v hv => by
        have hnt : (st1.site v).kind ≠ .terminal := fun h' => by
          rw [(preSiteM_terminal _ st1 _ v).2 h'] at hv; cases hv
        have h1 := (hI v).e_nonterm (by rw [← hkind]; exact hnt)
        have hM0 : 0 ≤ P.M_aux := (abs_nonneg _).trans (hS.legal.a_bound v
          (by simpa [GlobalStageState.activeSet] using h1))
        refine pre_aux_abs hs2 hsit (X := xAux P) ?_ (fun u hu => ?_) v hv
        · have := C_A_pos P
          unfold xAux; linarith
        · rw [ha]
          exact acc_abs (I.cfg s k false) hS.coord (hS.small k false).2.2 hS.room hS.sites
            (fun i hi => hS.legal.a_bound i hi) hI u (by rw [← hkind]; exact hu)
      defect := defect_init (by have := hfit.L_big; omega) hE1 σ₁ hfit.convErr fun i hq hi => by
        change i ∈ (ofAcc (H.clock s.val) st1 _).act at hi
        change (ofAcc (H.clock s.val) st1 _).S2 i ≤ _
        rw [hsame.act_eq] at hi
        rw [hsame.S2_eq]
        rw [← hrun] at hi ⊢
        refine defect_before hS.row hR hS.tile hS.clock hj aux hi hq ?_
        rw [OrdinaryTile.torusLinfDist_self, Nat.cast_zero]
        exact Real.rpow_nonneg (H.clock_pos s.val).le _ }

/-- **Entry facts of the first trial of tile `j`**, from soundness of the tiles before `j`. -/
theorem tileEntry_main (hS : StageIn I CD A_pass R₀ Rv η hC hCD hA0 hCsp s ηs st0)
    (h : BeforeIn F A_pass signOf s ω d st0 τ τ' hz j)
    (hj : j < (sched F A_pass signOf s).order.length) :
    TileEntry ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
      (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
      A_pass Rv η (xAux P) (signOf (prefixAccM (sched F A_pass signOf s) ω d st0 j).st)
      (prefixAccM (sched F A_pass signOf s) ω d st0 j).st
      (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass :=
  tileEntry_common hS h hj false ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩ (fun h => h)
    (fun _ _ _ h => h) (fun _ => rfl) (fun _ => rfl)

/-- **Entry facts of the retry of tile `j`** from the rollback, from soundness of the tiles before `j`.
The outcome of the first trial of tile `j` is not used. -/
theorem tileEntry_retry (hS : StageIn I CD A_pass R₀ Rv η hC hCD hA0 hCsp s ηs st0)
    (h : BeforeIn F A_pass signOf s ω d st0 τ τ' hz j)
    (hj : j < (sched F A_pass signOf s).order.length) :
    TileEntry ((sched F A_pass signOf s).retryCfg (sched F A_pass signOf s).order[j])
      (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
      A_pass Rv η (xAux P)
      (signOf (rollbackM (sched F A_pass signOf s) (prefixAccM (sched F A_pass signOf s) ω d st0 j)
        (sched F A_pass signOf s).order[j]))
      (rollbackM (sched F A_pass signOf s) (prefixAccM (sched F A_pass signOf s) ω d st0 j)
        (sched F A_pass signOf s).order[j])
      (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass := by
  refine tileEntry_common hS h hj true (same_markPending _ _ _ _) (fun h => h.markPending _)
    (fun _ _ _ h1 => entrySites_retry h1 _ (fun v => h.truth.sign_rule _ v)
      (fun v => h.truth.sign_rule _ v) (fun v hv => hv)) (fun v => ?_) (fun v => ?_)
  · unfold rollbackM; exact markPending_kind _ _ _
  · unfold rollbackM markPending; dsimp only; split_ifs <;> rfl

end Concrete

end

end Anderson3D.OrdinaryTile.GapAPre
