import Anderson3D.GapALegalRowPrefix

/-!
# Boundary values, step (11), part 1: one tile changes the physical inverse little

`rowStep_of_run` keeps only the growth of the norms `W`, `U` along a tile. The records of the exact
run are differences (`Tracked.W`, `Tracked.U`). With the exact transformation of the normalization
along the run (`GaugeAt`) they bound the change of the physical inverse itself.

* `gf ini st i`: factor `1 - (a_st - a_ini) r_ini` at a coupled site, `1` at an auxiliary one.
* `gauge_runTileFreeM`: `√A_st · gf = √A_ini`, `r_st · gf = r_ini` at every survivor, for every
  sample. No choice of a branch of the root enters.
* `tile_pair`, `tile_diag`: `‖G' i j - gf i * gf j * G i j‖` is at most the record divided by `m`.
-/

namespace Anderson3D.Bdry

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- Gauge factor from the entering trial state `ini` to `st`. -/
def gf (ini st : TileExecState P H T) (i : Torus3D H.L) : ℂ :=
  if (ini.curSt.site i).kind = .coupled then
    1 - (((st.curSt.site i).a - (ini.curSt.site i).a : ℝ) : ℂ) * (ini.curSt.site i).rExact
  else 1

/-- Exact transformation of the normalization of the site `i` between `ini` and `st`. -/
structure GaugeAt (ini st : TileExecState P H T) (i : Torus3D H.L) : Prop where
  kind : (st.curSt.site i).kind = (ini.curSt.site i).kind
  ell : (st.curSt.site i).ℓ = (ini.curSt.site i).ℓ
  sq : st.sqrtA i * gf ini st i = ini.sqrtA i
  rEx : (st.curSt.site i).rExact * gf ini st i = (ini.curSt.site i).rExact

lemma GaugeAt.congr {ini st st' : TileExecState P H T} {i : Torus3D H.L} (h : GaugeAt ini st i)
    (h1 : st'.curSt.site i = st.curSt.site i) (h2 : st'.sqrtA i = st.sqrtA i) :
    GaugeAt ini st' i := by
  have hg : gf ini st' i = gf ini st i := by unfold gf; rw [h1]
  exact ⟨by rw [h1, h.kind], by rw [h1, h.ell], by rw [h2, hg, h.sq], by rw [h1, hg, h.rEx]⟩

lemma gf_self (ini : TileExecState P H T) (i : Torus3D H.L) : gf ini ini i = 1 := by
  unfold gf; split_ifs <;> simp

lemma gaugeAt_self (ini : TileExecState P H T) (i : Torus3D H.L) : GaugeAt ini ini i :=
  ⟨rfl, rfl, by rw [gf_self, mul_one], by rw [gf_self, mul_one]⟩

lemma one_sub_ne_zero {x : ℝ} {r : ℂ} (hr : r.im ≠ 0) : 1 - (x : ℂ) * r ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, zero_sub, Complex.zero_im, neg_eq_zero, mul_eq_zero, hr, or_false] at h1
  rw [h1] at h
  simp at h

/-- A coupled slot: the factors compose. -/
lemma GaugeAt.coupled {ini st st' : TileExecState P H T} {i : Torus3D H.L} (h : GaugeAt ini st i)
    (hk : (st.curSt.site i).kind = .coupled) (hr : (ini.curSt.site i).rExact.im ≠ 0)
    (h1 : (st'.curSt.site i).kind = (st.curSt.site i).kind)
    (h2 : (st'.curSt.site i).ℓ = (st.curSt.site i).ℓ)
    (h3 : (st'.curSt.site i).rExact = (st.curSt.site i).rExact /
      (1 - (((st'.curSt.site i).a - (st.curSt.site i).a : ℝ) : ℂ) * (st.curSt.site i).rExact))
    (h4 : st'.sqrtA i = st.sqrtA i /
      (1 - (((st'.curSt.site i).a - (st.curSt.site i).a : ℝ) : ℂ) * (st.curSt.site i).rExact)) :
    GaugeAt ini st' i := by
  have hk0 : (ini.curSt.site i).kind = .coupled := by rw [← h.kind, hk]
  have e1 : gf ini st' i = 1 - (((st'.curSt.site i).a - (ini.curSt.site i).a : ℝ) : ℂ) *
      (ini.curSt.site i).rExact := by unfold gf; rw [ite_eq_left hk0]
  have e2 : gf ini st i = 1 - (((st.curSt.site i).a - (ini.curSt.site i).a : ℝ) : ℂ) *
      (ini.curSt.site i).rExact := by unfold gf; rw [ite_eq_left hk0]
  set D : ℂ := 1 - (((st'.curSt.site i).a - (st.curSt.site i).a : ℝ) : ℂ) *
    (st.curSt.site i).rExact with hD
  have e3 : gf ini st' i = gf ini st i * D := by
    have h5 := h.rEx
    rw [hD, mul_sub, mul_one, mul_comm (gf ini st i), mul_assoc, h5, e1, e2]
    push_cast; ring
  have hne : gf ini st' i ≠ 0 := by rw [e1]; exact one_sub_ne_zero hr
  have hDne : D ≠ 0 := fun h0 => hne (by rw [e3, h0, mul_zero])
  refine ⟨h1.trans h.kind, h2.trans h.ell, ?_, ?_⟩
  · rw [h4, e3, ← h.sq]; field_simp
  · rw [h3, e3]
    calc _ = (st.curSt.site i).rExact * gf ini st i * (D / D) := by ring
      _ = _ := by rw [div_self hDne, mul_one, h.rEx]

/-- An auxiliary slot changes neither the normalization nor `r`. -/
lemma GaugeAt.auxiliary {ini st st' : TileExecState P H T} {i : Torus3D H.L}
    (h : GaugeAt ini st i) (hk : (ini.curSt.site i).kind ≠ .coupled)
    (h1 : (st'.curSt.site i).kind = (st.curSt.site i).kind)
    (h2 : (st'.curSt.site i).ℓ = (st.curSt.site i).ℓ)
    (h3 : (st'.curSt.site i).rExact = (st.curSt.site i).rExact)
    (h4 : st'.sqrtA i = st.sqrtA i) : GaugeAt ini st' i := by
  have e1 : gf ini st' i = 1 := by unfold gf; rw [ite_eq_right hk]
  have e2 : gf ini st i = 1 := by unfold gf; rw [ite_eq_right hk]
  exact ⟨h1.trans h.kind, h2.trans h.ell, by rw [h4, e1, ← e2, h.sq],
    by rw [h3, e1, ← e2, h.rEx]⟩

/-- **One step of the exact algorithm.** -/
theorem gauge_step {ini st : TileExecState P H T} (hT : Tracked T ini st)
    (h : ∀ i ∈ st.curSt.activeSet, GaugeAt ini st i)
    (hr : ∀ i ∈ ini.curSt.activeSet, (ini.curSt.site i).kind = .coupled →
      (ini.curSt.site i).rExact.im ≠ 0)
    (hall : T.allAux = true → ∀ x ∈ T.slotList, (ini.curSt.site x).kind ≠ .coupled)
    (A_pass : ℝ) (ω : TileOmega P H T) :
    ∀ i ∈ (stepTileExec T A_pass ω st).curSt.activeSet,
      GaugeAt ini (stepTileExec T A_pass ω st) i := by
  unfold stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  swap
  · simp only [hk, ↓reduceDIte]
    exact fun i hi => (h i hi).congr rfl rfl
  simp only [hk, ↓reduceDIte]
  by_cases hstop : st.stopped = true
  · simp only [hstop, ↓reduceIte]
    exact fun i hi => (h i hi).congr rfl rfl
  simp only [hstop, Bool.false_eq_true, ↓reduceIte]
  by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
  swap
  · simp only [hrem, ↓reduceDIte]
    exact fun i hi => (h i hi).congr rfl rfl
  simp only [hrem, ↓reduceDIte]
  set x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem with hxdef
  have hx : x ∈ st.remSlots := List.getElem_mem hrem
  by_cases hterm : (st.curSt.site x).kind = .terminal
  · simp only [hterm, ↓reduceIte]
    exact fun i hi => (h i hi).congr rfl rfl
  simp only [hterm, ↓reduceIte]
  have hxa : x ∈ st.curSt.activeSet := by simp [GlobalStageState.activeSet, hterm]
  have hoth : ∀ (st' : TileExecState P H T) (sd : SiteData),
      st'.curSt.site = (fun i => if i = x then sd else st.curSt.site i) →
      (∀ i, i ≠ x → st'.sqrtA i = st.sqrtA i) → GaugeAt ini st' x →
      ∀ i ∈ st'.curSt.activeSet, GaugeAt ini st' i := by
    intro st' sd h1 h2 h3 i hi
    by_cases hix : i = x
    · rw [hix]; exact h3
    · have h4 : st'.curSt.site i = st.curSt.site i := by rw [h1]; simp [hix]
      have hi' : i ∈ st.curSt.activeSet := by
        simpa [GlobalStageState.activeSet, h4] using hi
      exact (h i hi').congr h4 (h2 i hix)
  by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
  · simp only [haux, ↓reduceIte]
    have hkx : (ini.curSt.site x).kind ≠ .coupled := by
      rcases haux with h1 | h1
      · rw [← (h x hxa).kind, h1]; exact fun h => by cases h
      · exact hall h1 x (hT.rem x hx)
    refine hoth _ _ rfl (fun _ _ => rfl) ?_
    refine (h x hxa).auxiliary hkx ?_ ?_ ?_ rfl
    all_goals simp only [advanceTileRecords, ↓reduceIte, auxSlotUpdate]
  simp only [haux, ↓reduceIte]
  have hkx : (st.curSt.site x).kind = .coupled := by
    cases hc : (st.curSt.site x).kind with
    | coupled => rfl
    | auxiliary => exact absurd (Or.inl hc) haux
    | terminal => exact absurd hc hterm
  have hcasc : ∀ (st' : TileExecState P H T) (Z : Finset (Torus3D H.L)) (g : Torus3D H.L → SiteData),
      (∀ i, st'.curSt.site i = if i ∈ Z then g i else st.curSt.site i) →
      (∀ i, (g i).kind = .terminal) → st'.sqrtA = st.sqrtA →
      ∀ i ∈ st'.curSt.activeSet, GaugeAt ini st' i := by
    intro st' Z g h1 h2 h3 i hi
    have hi1 := (Finset.mem_filter.1 hi).2
    have hiZ : i ∉ Z := fun hc => hi1 (by rw [h1, ite_eq_left hc]; exact h2 i)
    have h4 : st'.curSt.site i = st.curSt.site i := by rw [h1, ite_eq_right hiZ]
    have hi' : i ∈ st.curSt.activeSet := by
      rw [h4] at hi1; simpa [GlobalStageState.activeSet] using hi1
    exact (h i hi').congr h4 (by rw [h3])
  have hcpl : ∀ (st' : TileExecState P H T) (f : Bool),
      st'.curSt.site = (fun i => if i = x then
        (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).1 else st.curSt.site i) →
      st'.sqrtA = (fun i => if i = x then st.sqrtA x /
        (1 - ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).2.2.1 : ℂ) *
          (st.curSt.site x).rExact) else st.sqrtA i) →
      ∀ i ∈ st'.curSt.activeSet, GaugeAt ini st' i := by
    intro st' f h1 h2
    refine hoth st' _ h1 (fun i hi => by rw [h2]; simp [hi]) ?_
    refine (h x hxa).coupled hkx (hr x (hT.act hxa) (by rw [← (h x hxa).kind, hkx])) ?_ ?_ ?_ ?_
    · rw [h1]; simp [coupledSlotUpdate]
    · rw [h1]; simp [coupledSlotUpdate]
    · rw [h1]; simp [coupledSlotUpdate]
    · rw [h1, h2]; simp [coupledSlotUpdate]
  split_ifs
  all_goals first
    | exact fun i hi => (h i hi).congr rfl rfl
    | exact hcasc _ _ _ (fun _ => rfl) (fun _ => rfl) rfl
    | exact hcpl _ _ rfl rfl

variable {K : RowConst} {R : RunConst} {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}

/-- A site which is coupled after the preconversion has its old data. -/
lemma init_site_coupled {σ₀ : Torus3D H.L → Bool} {i : Torus3D H.L}
    (hk : ((initTileExecStateM T st0 mass0 σ₀).curSt.site i).kind = .coupled) :
    i ∉ T.preconvSet st0 ∧ (initTileExecStateM T st0 mass0 σ₀).curSt.site i = st0.site i := by
  have hs : (initTileExecStateM T st0 mass0 σ₀).curSt.site i =
      if i ∈ T.preconvSet st0 then preconvertSite (mass0 i * T.t) (st0.site i) else st0.site i := rfl
  by_cases hi : i ∈ T.preconvSet st0
  · exfalso
    rw [hs, ite_eq_left hi] at hk
    unfold preconvertSite at hk
    by_cases h : (st0.site i).kind = .coupled
    · rw [ite_eq_left h] at hk; cases hk
    · rw [ite_eq_right h] at hk; exact h hk
  · exact ⟨hi, by rw [hs, ite_eq_right hi]⟩

/-- **The normalization along the exact run**, for every sample and at every prefix. -/
theorem gauge_runTileFreeM (hE : EntryOK K R T.t st0 mass0) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (ω : TileOmega P H T) :
    ∀ i ∈ (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSet,
      GaugeAt (initTileExecStateM T st0 mass0 σ₀) (runTileFreeM T st0 mass0 σ₀ A_pass k ω) i := by
  have hact := init_act T st0 mass0 σ₀
  have hr : ∀ i ∈ (initTileExecStateM T st0 mass0 σ₀).curSt.activeSet,
      ((initTileExecStateM T st0 mass0 σ₀).curSt.site i).kind = .coupled →
      ((initTileExecStateM T st0 mass0 σ₀).curSt.site i).rExact.im ≠ 0 := by
    intro i hi hk h0
    rw [hact] at hi
    obtain ⟨-, hs⟩ := init_site_coupled hk
    rw [hs] at h0
    have h1 := ((hE.site i).coord hi).2.2
    rw [h0, mul_zero] at h1
    exact absurd K.hc (not_lt.2 h1)
  have hall : T.allAux = true → ∀ x ∈ T.slotList,
      ((initTileExecStateM T st0 mass0 σ₀).curSt.site x).kind ≠ .coupled := by
    intro h x hx hk
    obtain ⟨h1, h2⟩ := init_site_coupled hk
    apply h1
    unfold TileConfig.preconvSet TileConfig.Q_tile
    rw [ite_eq_left h]
    refine Finset.mem_inter.2 ⟨List.mem_toFinset.2 hx, ?_⟩
    rw [h2] at hk
    simp [GlobalStageState.activeSet, hk]
  induction k with
  | zero => exact fun i _ => gaugeAt_self _ i
  | succ k ih =>
    intro i hi
    exact (gauge_step (tracked_runTileFreeM T st0 mass0 σ₀ A_pass k ω) ih hr hall A_pass ω i
      hi).congr rfl rfl

section Tile

variable (hE : EntryOK K R T.t st0 mass0) (σ₀ : Torus3D H.L → Bool) {A_pass : ℝ}
  (ω : TileOmega P H T)
  (hok : ExecOK T (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω))
  (hsite : ∀ i, SiteOK K R T.t (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).curSt
    (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).portMass i)
  (hrec : GapLoc.RecBound T A_pass 2 (3 / 5) 1 (T.K_0 ∩ st0.activeSet)
    (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω))
include hE hok hsite hrec

/-- **Off-diagonal change of the physical inverse in one tile.** -/
theorem tile_pair {i j : Torus3D H.L} (hiQ : i ∈ T.Q_test) (hjQ : j ∈ T.Q_test)
    (hi : i ∈ (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).curSt.activeSet)
    (hj : j ∈ (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).curSt.activeSet) (hij : i ≠ j) :
    wt i j * ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω)).res i j -
      gf (initTileExecStateM T st0 mass0 σ₀) (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω) i *
      gf (initTileExecStateM T st0 mass0 σ₀) (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω) j *
        (ofAcc T.t st0 mass0).res i j‖ ≤ 2 * K.t ^ Freedman.sPar / R.m := by
  have hTr := tracked_runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω
  have hG := gauge_runTileFreeM hE σ₀ A_pass T.numSlots ω
  have hiok := init_execOK hE σ₀
  have hres := init_res hE σ₀
  rw [ofExec_res hiok.hHG] at hres
  rw [ofExec_res hok.hHG, ← hres]
  set ini := initTileExecStateM T st0 mass0 σ₀ with hini
  set fin := runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω with hfin
  have hw := wt_nonneg i j
  have h4 := hrec.W i hiQ j hjQ
  rw [hTr.W i hi j hj, wt_eq_weight, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw,
    hE.t_eq] at h4
  have h5 : tilePhysW T fin i j - tilePhysW T ini i j = fin.sqrtA i * fin.sqrtA j *
      (fin.fullG i j - gf ini fin i * gf ini fin j * ini.fullG i j) := by
    unfold tilePhysW TrialUpdates.physW
    simp only [hij, false_and, ↓reduceIte, sub_zero]
    rw [← (hG i hi).sq, ← (hG j hj).sq]; ring
  have hsq : ∀ k ∈ fin.curSt.activeSet, Real.sqrt R.m ≤ ‖fin.sqrtA k‖ := fun k hk => by
    rw [← hok.sqrt_norm hk]
    exact Real.sqrt_le_sqrt ((hsite k).A_ge hk)
  have h6 : R.m ≤ ‖fin.sqrtA i‖ * ‖fin.sqrtA j‖ := by
    rw [← Real.mul_self_sqrt R.m_pos.le]
    exact mul_le_mul (hsq i hi) (hsq j hj) (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [h5, norm_mul, norm_mul] at h4
  rw [le_div_iff₀ R.m_pos]
  refine le_trans ?_ h4
  have h7 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hw
    (norm_nonneg (fin.fullG i j - gf ini fin i * gf ini fin j * ini.fullG i j)))
  linarith

/-- **Diagonal change of the physical inverse in one tile.** -/
theorem tile_diag {i : Torus3D H.L} (hiQ : i ∈ T.Q_test)
    (hi : i ∈ (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).curSt.activeSet) :
    ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω)).res i i -
      gf (initTileExecStateM T st0 mass0 σ₀) (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω) i *
      gf (initTileExecStateM T st0 mass0 σ₀) (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω) i *
        (ofAcc T.t st0 mass0).res i i‖ ≤
      (2 * K.t ^ Freedman.sPar + K.C_ρ * ‖gf (initTileExecStateM T st0 mass0 σ₀)
        (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω) i - 1‖) / R.m := by
  have hTr := tracked_runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω
  have hG := gauge_runTileFreeM hE σ₀ A_pass T.numSlots ω
  have hiok := init_execOK hE σ₀
  have hres := init_res hE σ₀
  rw [← hres]
  set ini := initTileExecStateM T st0 mass0 σ₀ with hini
  set fin := runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω with hfin
  have hi0 := hTr.act hi
  have h4 := hrec.U i hiQ
  rw [hTr.U i hi, ← ofExec_U hok.hHG hi, ← ofExec_U hiok.hHG hi0, hE.t_eq] at h4
  have hA : (ofExec T ini).A i = (ofExec T fin).A i * (gf ini fin i * gf ini fin i) := by
    rw [ofExec_A hi0, ofExec_A hi, ← hiok.hsqA i hi0, ← hok.hsqA i hi, ← (hG i hi).sq]; ring
  have hρ : (ofExec T ini).rho i = (ofExec T fin).rho i * gf ini fin i := by
    have hk := (hG i hi).kind
    unfold MassState.rho
    change (if (ini.curSt.site i).kind = _ then (ini.curSt.site i).rExact else
      (ini.curSt.site i).rExact / ((ini.curSt.site i).ℓ : ℂ)) = (if (fin.curSt.site i).kind = _ then
      (fin.curSt.site i).rExact else (fin.curSt.site i).rExact / ((fin.curSt.site i).ℓ : ℂ)) * _
    rw [hk, (hG i hi).ell, ← (hG i hi).rEx]
    split_ifs <;> ring
  have h5 : (ofExec T fin).A i * ((ofExec T fin).res i i -
      gf ini fin i * gf ini fin i * (ofExec T ini).res i i) =
      ((ofExec T fin).U i - (ofExec T ini).U i) - (ofExec T fin).rho i * (gf ini fin i - 1) := by
    rw [MassState.U_eq, MassState.U_eq, hA, hρ]; ring
  have h6 : ‖(ofExec T fin).rho i‖ ≤ K.C_ρ := ((hsite i).coord hi).2.1
  have h7 : R.m ≤ ‖(ofExec T fin).A i‖ := (hsite i).A_ge hi
  rw [le_div_iff₀ R.m_pos, mul_comm]
  refine (mul_le_mul_of_nonneg_right h7 (norm_nonneg _)).trans ?_
  rw [← norm_mul, h5]
  refine (norm_sub_le _ _).trans (add_le_add h4 ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right h6 (norm_nonneg _)

/-- **Change of the physical inverse in one tile**, for a pair (equal or not) whose gauge factors
are within `ε` of one. The entering entry is bounded by `max R.g (R.W₀ / R.m)`, uniformly in the
clock (`EntryOK.pass_le`); the bound `K.g₀` of `EntryOK.decay` is of order `1/t` and useless here. -/
theorem tile_res {i j : Torus3D H.L} (hiQ : i ∈ T.Q_test) (hjQ : j ∈ T.Q_test)
    (hi : i ∈ (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).curSt.activeSet)
    (hj : j ∈ (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).curSt.activeSet) {ε : ℝ}
    (hε : ε ≤ 1)
    (hgi : ‖gf (initTileExecStateM T st0 mass0 σ₀)
      (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω) i - 1‖ ≤ ε)
    (hgj : ‖gf (initTileExecStateM T st0 mass0 σ₀)
      (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω) j - 1‖ ≤ ε) :
    ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω)).res i j -
      (ofAcc T.t st0 mass0).res i j‖ ≤
      (2 * K.t ^ Freedman.sPar + K.C_ρ * ε) / R.m + 3 * ε * max R.g (R.W₀ / R.m) := by
  have hTr := tracked_runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω
  have hi0 : i ∈ st0.activeSet := init_act T st0 mass0 σ₀ ▸ hTr.act hi
  have hj0 : j ∈ st0.activeSet := init_act T st0 mass0 σ₀ ▸ hTr.act hj
  have hd := hE.pass_le hi0 hj0
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hgi
  have hm := R.m_pos
  have hmain : ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω)).res i j -
      gf (initTileExecStateM T st0 mass0 σ₀) (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω) i *
      gf (initTileExecStateM T st0 mass0 σ₀) (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω) j *
        (ofAcc T.t st0 mass0).res i j‖ ≤ (2 * K.t ^ Freedman.sPar + K.C_ρ * ε) / R.m := by
    by_cases hij : i = j
    · subst hij
      refine (tile_diag hE σ₀ ω hok hsite hrec hiQ hi).trans ?_
      have := K.hCρ
      gcongr
    · have h1 := tile_pair hE σ₀ ω hok hsite hrec hiQ hjQ hi hj hij
      have hw : 1 ≤ wt i j := Real.one_le_rpow
        (by linarith [show (0 : ℝ) ≤ (ResetGeom.torusLinfDist H.L i j : ℝ) from Nat.cast_nonneg _])
        (by unfold Freedman.betaPar; norm_num)
      refine (le_mul_of_one_le_left (norm_nonneg _) hw).trans (h1.trans ?_)
      have h2 := mul_nonneg K.hCρ hε0
      gcongr; linarith
  set a := gf (initTileExecStateM T st0 mass0 σ₀)
    (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω) i
  set b := gf (initTileExecStateM T st0 mass0 σ₀)
    (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω) j
  set G := (ofAcc T.t st0 mass0).res i j
  set G' := (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω)).res i j
  have h3 : ‖a * b - 1‖ ≤ 3 * ε := by
    have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [norm_mul]
    nlinarith [norm_nonneg (a - 1), norm_nonneg (b - 1), mul_le_mul hgi hgj (norm_nonneg _) hε0]
  have e : G' - G = (G' - a * b * G) + (a * b - 1) * G := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add hmain ?_)
  rw [norm_mul]
  exact mul_le_mul h3 hd (norm_nonneg _) (by positivity)

end Tile

end

end Anderson3D.Bdry
