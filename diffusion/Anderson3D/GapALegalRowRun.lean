import Anderson3D.GapALegalRowTile

/-!
# Part A, O3: the per-tile data `RowStep` from an accepted trial of the exact run

`rowStep_of_run`: for a trial of `runTileFreeM` from the accumulator state `(st0, mass0)` whose
FINAL records obey the outer bounds (`GapLoc.RecBound … 2 (3/5) 1`, part of `GapLoc.OuterBound`),
the step from the state before the preconversion to the end of the trial is a `RowStep`. Its
increases are the outer allowances plus the preconversion errors `convErr*`.

Inputs besides the record bounds: `EntryOK` (state before the tile), `ExitOK` (consistency and
coordinate caps at the end of the trial; part of the prestate conditions along the tile), and the
size of `K_0`.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

section General

variable {L : ℕ} [NeZero L]

lemma ofAcc_diag (t : ℝ) (st : GlobalStageState L) (mass : Torus3D L → ℝ) :
    (ofAcc t st mass).diag = mixedDiag t st mass := by
  funext i
  unfold MassState.diag mixedDiag ofAcc
  dsimp only
  cases hk : (st.site i).kind <;> simp [GlobalStageState.activeSet, hk]

/-- Same energy, clock, masses and relevant site data. -/
structure MassState.Same (M N : MassState L) : Prop where
  E_eq : N.E = M.E
  t_eq : N.t = M.t
  core : ∀ i, MassState.CoreEq (N.site i) (M.site i)
  mass : ∀ i, N.mass i = M.mass i

namespace MassState.Same

variable {M N : MassState L} (h : M.Same N)
include h

lemma act_eq : N.act = M.act := by
  ext i; exact act_iff_of_core (h.core i)
lemma diag_eq : N.diag = M.diag := funext fun i => diag_congr h.t_eq (h.core i) (h.mass i)
lemma op_eq : N.op = M.op := by unfold op; rw [h.diag_eq, h.E_eq]
lemma res_eq : N.res = M.res := by unfold res; rw [h.op_eq]
lemma A_eq : N.A = M.A := funext fun i => A_congr h.t_eq (h.core i) (h.mass i)
lemma U_eq' : N.U = M.U := funext fun i => by
  rw [MassState.U_eq, MassState.U_eq, h.A_eq, h.res_eq, rho_congr (h.core i)]
lemma W_eq : N.W = M.W := by unfold W; rw [h.A_eq, h.res_eq]
lemma H4_eq : N.H4 = M.H4 := by unfold H4; rw [h.act_eq, h.t_eq, h.W_eq]
lemma S2_eq : N.S2 = M.S2 := by unfold S2; rw [h.act_eq, h.t_eq, h.W_eq, h.U_eq']

end MassState.Same

/-- Replace the first state of a step by an equivalent one. -/
theorem RowStep.congr_left {K : RowConst} {M N M' : MassState L} {S Q : Finset (Torus3D L)}
    {δU δH δS δW : ℝ} (h : RowStep K N M' S Q δU δH δS δW) (e : M.Same N) :
    RowStep K M M' S Q δU δH δS δW where
  E_eq := h.E_eq.trans e.E_eq
  t_eq := h.t_eq.trans e.t_eq
  S_sub := h.S_sub
  S_act := by rw [← e.act_eq]; exact h.S_act
  off := fun i hi => by
    obtain ⟨⟨a1, a2, a3, a4⟩, b⟩ := h.off i hi
    obtain ⟨c1, c2, c3, c4⟩ := e.core i
    exact ⟨⟨a1.trans c1, a2.trans c2, a3.trans c3, a4.trans c4⟩, b.trans (e.mass i)⟩
  diag_change := by rw [← e.diag_eq]; exact h.diag_change
  passive := h.passive
  coord := h.coord
  card := h.card
  diam := h.diam
  lag := by rw [← e.U_eq']; exact h.lag
  fourth := by rw [← e.H4_eq]; exact h.fourth
  defect := by rw [← e.S2_eq]; exact h.defect
  pair := by rw [← e.W_eq]; exact h.pair

/-- **A tile without a committed trial** touches nothing. -/
theorem RowStep.idle {K : RowConst} {M M' : MassState L} (e : M.Same M') (δU δH δS δW : ℝ) :
    RowStep K M M' ∅ ∅ δU δH δS δW where
  E_eq := e.E_eq
  t_eq := e.t_eq
  S_sub := Finset.Subset.refl _
  S_act := Finset.empty_subset _
  off := fun i _ => ⟨e.core i, e.mass i⟩
  diag_change := fun _ h => absurd h (Finset.notMem_empty _)
  passive := fun _ h => absurd h (Finset.notMem_empty _)
  coord := fun _ h => absurd h (Finset.notMem_empty _)
  card := by simpa using K.hN
  diam := fun _ h => absurd h (Finset.notMem_empty _)
  lag := fun _ h => absurd h (Finset.notMem_empty _)
  fourth := fun _ h => absurd h (Finset.notMem_empty _)
  defect := fun _ h => absurd h (Finset.notMem_empty _)
  pair := fun _ h => absurd h (Finset.notMem_empty _)

end General

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Constants of the coordinates of a state: `|a| ≤ M_a`, `‖r‖ ≤ C_r`, `m ≤ ‖A‖`, stored error `e`,
lag cap `Λ`, fourth sum cap `H₀`, weighted pair cap `W₀`, cap `g`
of the diagonal of the inverse. -/
structure RunConst where
  M_a : ℝ
  C_r : ℝ
  m : ℝ
  e : ℝ
  Λ : ℝ
  H₀ : ℝ
  W₀ : ℝ
  g : ℝ
  m_pos : 0 < m
  m_le : m ≤ 1
  e_nn : 0 ≤ e
  M_a_nn : 0 ≤ M_a
  C_r_nn : 0 ≤ C_r
  Λ_nn : 0 ≤ Λ
  H₀_nn : 0 ≤ H₀
  W₀_nn : 0 ≤ W₀
  small : convA M_a C_r e ≤ m / 2

namespace RunConst

variable (R : RunConst) (K : RowConst)

/-- Relative error of `|A|` at a converted site, of the order of the stored error. -/
def η : ℝ := convA R.M_a R.C_r R.e / R.m
/-- Additive error of the lag at a converted site, `O(t)`. -/
def eU : ℝ := convU R.M_a R.C_r R.m K.M_A K.t R.e
/-- Preconversion error of the lag. -/
def convErrU : ℝ := R.η * R.Λ + R.eU K
/-- Preconversion error of the fourth sum. -/
def convErrH : ℝ := 15 * R.η * R.H₀
/-- Preconversion error of the weighted defect. -/
def convErrS : ℝ := K.t / K.c * K.M_A ^ 2 * R.g *
  (15 * R.η * R.Λ ^ 2 + 16 * R.Λ * R.eU K + 4 * R.eU K ^ 2)
/-- Preconversion error of a weighted pair. -/
def convErrW : ℝ := R.η * R.W₀

lemma η_nn : 0 ≤ R.η := by
  have := R.M_a_nn; have := R.C_r_nn; have := R.e_nn; have := R.m_pos
  unfold η convA; positivity
lemma η_le : R.η ≤ 1 := by
  unfold η; rw [div_le_one R.m_pos]; linarith [R.small, R.m_pos]
lemma eU_nn : 0 ≤ R.eU K := by
  have := R.M_a_nn; have := R.C_r_nn; have := R.e_nn; have := R.m_pos; have := K.hMA; have := K.ht
  unfold eU convU convA; positivity

end RunConst

/-- Coordinate caps of the site `i` of a state with masses. The stored error of a coupled site may
grow by a factor `4` when its slot is processed, i.e. when its mass changes from `1` to `q`. -/
structure SiteOK {L : ℕ} [NeZero L] (K : RowConst) (R : RunConst) (t : ℝ) (st : GlobalStageState L)
    (mass : Torus3D L → ℝ) (i : Torus3D L) : Prop where
  mass_pos : i ∈ st.activeSet → 0 < mass i ∧ mass i ≤ 1
  cpl : (st.site i).kind = .coupled → |(st.site i).a| ≤ R.M_a ∧ ‖(st.site i).rExact‖ ≤ R.C_r ∧
    ‖(st.site i).rStored‖ ≤ R.C_r ∧ ‖(st.site i).rStored - (st.site i).rExact‖ ≤ R.e ∧
    (mass i = 1 → ‖(st.site i).rStored - (st.site i).rExact‖ ≤ R.e / 4)
  A_ge : i ∈ st.activeSet → R.m ≤ ‖(ofAcc t st mass).A i‖
  coord : i ∈ st.activeSet → ‖(ofAcc t st mass).A i‖ ≤ K.M_A ∧ ‖(ofAcc t st mass).rho i‖ ≤ K.C_ρ ∧
    K.c ≤ mass i * t * (st.site i).rExact.im

/-- The caps depend on the site data (up to the pending flag and the clock index) and the mass. -/
lemma SiteOK.congr {L : ℕ} [NeZero L] {K : RowConst} {R : RunConst} {t : ℝ}
    {st st' : GlobalStageState L} {mass mass' : Torus3D L → ℝ} {i : Torus3D L}
    (h : SiteOK K R t st mass i) (hc : MassState.CoreEq (st'.site i) (st.site i))
    (hs : (st'.site i).rStored = (st.site i).rStored)
    (hm : i ∈ st.activeSet → mass' i = mass i) : SiteOK K R t st' mass' i := by
  have hact : i ∈ st'.activeSet ↔ i ∈ st.activeSet := by
    simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and, hc.1]
  have hM : (ofAcc t st' mass').mass i = (ofAcc t st mass).mass i := by
    change (if i ∈ st'.activeSet then mass' i else 0) = if i ∈ st.activeSet then mass i else 0
    by_cases hi : i ∈ st.activeSet
    · rw [ite_eq_left (hact.2 hi), ite_eq_left hi, hm hi]
    · rw [ite_eq_right (fun h => hi (hact.1 h)), ite_eq_right hi]
  have hA := MassState.A_congr (M := ofAcc t st mass) (M' := ofAcc t st' mass') rfl hc hM
  have hr := MassState.rho_congr (M := ofAcc t st mass) (M' := ofAcc t st' mass') hc
  refine ⟨fun hi => ?_, fun hk => ?_, fun hi => ?_, fun hi => ?_⟩
  · rw [hm (hact.1 hi)]; exact h.mass_pos (hact.1 hi)
  · have hk' : (st.site i).kind = .coupled := hc.1 ▸ hk
    have hi : i ∈ st.activeSet := by simp [GlobalStageState.activeSet, hk']
    rw [hs, hc.2.1, hc.2.2.2, hm hi]; exact h.cpl hk'
  · rw [hA]; exact h.A_ge (hact.1 hi)
  · rw [hA, hr, hm (hact.1 hi), hc.2.2.2]; exact h.coord (hact.1 hi)

lemma coordOK_of_siteOK {L : ℕ} [NeZero L] {K : RowConst} {R : RunConst} {t : ℝ}
    {st : GlobalStageState L} {mass : Torus3D L → ℝ} (h : ∀ i, SiteOK K R t st mass i) :
    CoordOK K (ofAcc t st mass) := fun i hi => by
  rw [ofAcc_act] at hi
  obtain ⟨h1, h2, h3⟩ := (h i).coord hi
  refine ⟨h1, h2, ?_⟩
  change K.c ≤ (if i ∈ st.activeSet then mass i else 0) * t * (st.site i).rExact.im
  rw [ite_eq_left hi]; exact h3

/-- State before a tile. -/
structure EntryOK {L : ℕ} [NeZero L] (K : RowConst) (R : RunConst) (t : ℝ)
    (st0 : GlobalStageState L) (mass0 : Torus3D L → ℝ) : Prop where
  t_eq : t = K.t
  site : ∀ i, SiteOK K R t st0 mass0 i
  unit : IsUnit (ofAcc t st0 mass0).op.det
  decay : ∀ x ∈ st0.activeSet, ∀ y ∈ st0.activeSet, ‖(ofAcc t st0 mass0).res x y‖ ≤ K.g₀
  lag_le : ∀ i ∈ st0.activeSet, ‖(ofAcc t st0 mass0).U i‖ ≤ R.Λ
  fourth_le : ∀ i ∈ st0.activeSet, (ofAcc t st0 mass0).H4 i ≤ R.H₀
  pair_le : ∀ i ∈ st0.activeSet, ∀ j ∈ st0.activeSet, i ≠ j →
    wt i j * (ofAcc t st0 mass0).W i j ≤ R.W₀
  green_le : ∀ i ∈ st0.activeSet, ‖(ofAcc t st0 mass0).res i i‖ ≤ R.g

namespace EntryOK

variable {L : ℕ} [NeZero L] {K : RowConst} {R : RunConst} {t : ℝ} {st0 : GlobalStageState L}
  {mass0 : Torus3D L → ℝ} (h : EntryOK K R t st0 mass0)
include h

lemma coord : CoordOK K (ofAcc t st0 mass0) := coordOK_of_siteOK h.site
lemma mass_pos : ∀ i ∈ st0.activeSet, 0 < mass0 i ∧ mass0 i ≤ 1 := fun i hi => (h.site i).mass_pos hi
lemma A_ge : ∀ i ∈ st0.activeSet, R.m ≤ ‖(ofAcc t st0 mass0).A i‖ := fun i hi => (h.site i).A_ge hi

end EntryOK

/-- The diagonal of the inverse is bounded by the lag. -/
lemma SiteOK.green_le {L : ℕ} [NeZero L] {K : RowConst} {R : RunConst} {t : ℝ}
    {st : GlobalStageState L} {mass : Torus3D L → ℝ} {i : Torus3D L} (h : SiteOK K R t st mass i)
    (hi : i ∈ st.activeSet) (hU : ‖(ofAcc t st mass).U i‖ ≤ R.Λ) :
    ‖(ofAcc t st mass).res i i‖ ≤ (R.Λ + K.C_ρ) / R.m := by
  have h1 : (ofAcc t st mass).A i * (ofAcc t st mass).res i i =
      (ofAcc t st mass).U i + (ofAcc t st mass).rho i := by rw [MassState.U_eq]; ring
  have h2 := (norm_add_le _ _).trans (add_le_add hU (h.coord hi).2.1)
  rw [← h1, norm_mul] at h2
  rw [le_div_iff₀ R.m_pos, mul_comm]
  exact (mul_le_mul_of_nonneg_right (h.A_ge hi) (norm_nonneg _)).trans h2

/-- **Bound of the inverse at surviving sites, uniform in the clock**: from the lag on the diagonal
and from the weighted pairs off the diagonal. -/
lemma EntryOK.pass_le {L : ℕ} [NeZero L] {K : RowConst} {R : RunConst} {t : ℝ}
    {st0 : GlobalStageState L} {mass0 : Torus3D L → ℝ} (h : EntryOK K R t st0 mass0)
    {i j : Torus3D L} (hi : i ∈ st0.activeSet) (hj : j ∈ st0.activeSet) :
    ‖(ofAcc t st0 mass0).res i j‖ ≤ max R.g (R.W₀ / R.m) := by
  by_cases hij : i = j
  · subst hij; exact (h.green_le i hi).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have h1 := h.pair_le i hi j hj hij
    have hw : 1 ≤ wt i j := Real.one_le_rpow
      (by linarith [show (0 : ℝ) ≤ (ResetGeom.torusLinfDist L i j : ℝ) from Nat.cast_nonneg _])
      (by unfold Freedman.betaPar; norm_num)
    have hWn : 0 ≤ (ofAcc t st0 mass0).W i j := by unfold MassState.W; positivity
    have h2 : (ofAcc t st0 mass0).W i j ≤ R.W₀ := by nlinarith
    have hm := R.m_pos.le
    have e1 := Real.sqrt_le_sqrt ((h.site i).A_ge hi)
    have e2 := Real.sqrt_le_sqrt ((h.site j).A_ge hj)
    have h3 : R.m * ‖(ofAcc t st0 mass0).res i j‖ ≤ (ofAcc t st0 mass0).W i j := by
      unfold MassState.W
      calc _ = Real.sqrt R.m * ‖(ofAcc t st0 mass0).res i j‖ * Real.sqrt R.m := by
            rw [mul_right_comm, Real.mul_self_sqrt hm]
        _ ≤ _ := by gcongr
    rw [le_div_iff₀ R.m_pos, mul_comm]
    exact h3.trans h2

/-- State at the end of a trial: the inverse and the square roots are consistent, and at the sites
which the trial has preconverted or edited the coordinates and the diagonal change are bounded. -/
structure ExitOK (K : RowConst) (R : RunConst) (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ) (fin : TileExecState P H T) : Prop where
  ok : ExecOK T fin
  site : ∀ i ∈ T.preconvSet st0 ∪ fin.editedSet, SiteOK K R T.t fin.curSt fin.portMass i
  diag : ∀ i ∈ T.preconvSet st0 ∪ fin.editedSet,
    ‖tilePhysDiag T fin i - (ofAcc T.t st0 mass0).diag i‖ ≤ K.B_D

section Conv

variable {K : RowConst} {R : RunConst} {T : TileConfig P H s l} {st0 : GlobalStageState H.L}
  {mass0 : Torus3D H.L → ℝ}

lemma init_act (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (σ₀ : Torus3D H.L → Bool) :
    (initTileExecStateM T st0 mass0 σ₀).curSt.activeSet = st0.activeSet :=
  preconvertStateM_activeSet _ _ _ _

variable (hE : EntryOK K R T.t st0 mass0) (σ₀ : Torus3D H.L → Bool)
include hE

lemma init_diag : tilePhysDiag T (initTileExecStateM T st0 mass0 σ₀) =
    (ofAcc T.t st0 mass0).diag := by
  rw [ofAcc_diag, ← preconvertStateM_mixedDiag T.t st0 mass0 (T.preconvSet st0) (fun i hi =>
    mul_ne_zero (hE.mass_pos i (preconvSet_subset_active T st0 hi)).1.ne' T.t_pos.ne')]
  rw [← ofAcc_diag, ← ofExec_diag]
  congr 1
  unfold ofExec ofAcc
  congr 1
  funext i
  change (if i ∈ (preconvertStateM T.t st0 mass0 (T.preconvSet st0)).activeSet then
    (if i ∈ (preconvertStateM T.t st0 mass0 (T.preconvSet st0)).activeSet then mass0 i else 0)
      else 0) = _
  split_ifs <;> rfl

lemma init_res : (ofExec T (initTileExecStateM T st0 mass0 σ₀)).res = (ofAcc T.t st0 mass0).res := by
  unfold MassState.res MassState.op; rw [ofExec_diag, init_diag hE σ₀]; rfl

/-- **Preconversion at one site of the tile.** -/
theorem init_site : ∀ i ∈ st0.activeSet,
    R.m / 2 ≤ ‖(ofExec T (initTileExecStateM T st0 mass0 σ₀)).A i‖ ∧
    ‖(ofExec T (initTileExecStateM T st0 mass0 σ₀)).A i‖ ≤
      (1 + R.η) * ‖(ofAcc T.t st0 mass0).A i‖ ∧
    ‖(ofExec T (initTileExecStateM T st0 mass0 σ₀)).U i‖ ≤
      (1 + R.η) * ‖(ofAcc T.t st0 mass0).U i‖ + R.eU K := by
  have hact := init_act T st0 mass0 σ₀
  have hres := init_res hE σ₀
  intro i hi
  have hi' : i ∈ (initTileExecStateM T st0 mass0 σ₀).curSt.activeSet := by rw [hact]; exact hi
  have hm1 : (ofExec T (initTileExecStateM T st0 mass0 σ₀)).mass i = mass0 i := by
    change (if i ∈ _ then (initTileExecStateM T st0 mass0 σ₀).portMass i else 0) = _
    rw [ite_eq_left hi', initM_portMass, ite_eq_left hi]
  have hm0 : (ofAcc T.t st0 mass0).mass i = mass0 i := by
    change (if i ∈ st0.activeSet then mass0 i else 0) = _
    rw [ite_eq_left hi]
  have hsite : (ofExec T (initTileExecStateM T st0 mass0 σ₀)).site i =
      if i ∈ T.preconvSet st0 then preconvertSite (mass0 i * T.t) (st0.site i)
      else st0.site i := rfl
  have hsite0 : (ofAcc T.t st0 mass0).site i = st0.site i := rfl
  have ht1 : (ofExec T (initTileExecStateM T st0 mass0 σ₀)).t = T.t := rfl
  have ht0 : (ofAcc T.t st0 mass0).t = T.t := rfl
  by_cases hc : i ∈ T.preconvSet st0 ∧ (st0.site i).kind = .coupled
  · obtain ⟨hiS, hk⟩ := hc
    obtain ⟨hmp, hmo⟩ := hE.mass_pos i hi
    obtain ⟨ha, hr1, hr2, hr3, -⟩ := (hE.site i).cpl hk
    have hA0 : (ofAcc T.t st0 mass0).A i =
        Replay.A_coupled (st0.site i).a (mass0 i * T.t) (st0.site i).rExact := by
      unfold MassState.A; rw [hm0, hsite0, ht0, ite_eq_left hk]
    have hU0 : (ofAcc T.t st0 mass0).U i =
        Replay.U_coupled (st0.site i).a (mass0 i * T.t) (st0.site i).rExact
          ((ofAcc T.t st0 mass0).res i i) := by
      unfold MassState.U; rw [hm0, hsite0, ht0, ite_eq_left hk]
    have hAm := hE.A_ge i hi
    have hAM := (hE.coord i (by rw [ofAcc_act]; exact hi)).1
    rw [hA0] at hAm hAM
    have h := conv_site (τ := mass0 i * T.t) (t := T.t) (st0.site i) hk
      ((ofAcc T.t st0 mass0).res i i) (mul_pos hmp T.t_pos)
      (mul_le_of_le_one_left T.t_pos.le hmo) T.t_le_one ha hr1 hr2 hr3 R.m_pos R.m_le
      hAm hAM R.small
    obtain ⟨k1, k2, k3, k4⟩ := h
    have hne : ¬ (preconvertSite (mass0 i * T.t) (st0.site i)).kind = .coupled := by
      rw [k1]; exact fun h => by cases h
    rw [hA0, hU0]
    have hA1 : ‖(ofExec T (initTileExecStateM T st0 mass0 σ₀)).A i‖ =
        (preconvertSite (mass0 i * T.t) (st0.site i)).ℓ := by
      unfold MassState.A
      rw [hsite, ite_eq_left hiS, ite_eq_right hne, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [R.m_pos])]
    rw [hA1]
    refine ⟨k2, k3, ?_⟩
    · unfold MassState.U
      rw [hsite, ite_eq_left hiS, ite_eq_right hne, hres]
      unfold RunConst.eU
      rw [← hE.t_eq]
      exact k4
  · have hsite' : (ofExec T (initTileExecStateM T st0 mass0 σ₀)).site i =
        (ofAcc T.t st0 mass0).site i := by
      rw [hsite, hsite0]
      by_cases hiS : i ∈ T.preconvSet st0
      · rw [ite_eq_left hiS]
        unfold preconvertSite
        rw [ite_eq_right (fun h => hc ⟨hiS, h⟩)]
      · rw [ite_eq_right hiS]
    have hA : (ofExec T (initTileExecStateM T st0 mass0 σ₀)).A i = (ofAcc T.t st0 mass0).A i := by
      unfold MassState.A; rw [hsite', hm1, hm0, ht1, ht0]
    have hU : (ofExec T (initTileExecStateM T st0 mass0 σ₀)).U i = (ofAcc T.t st0 mass0).U i := by
      unfold MassState.U; rw [hsite', hm1, hm0, hres, ht1, ht0]
    have h1 := R.η_nn
    have h2 := R.eU_nn K
    rw [hA, hU]
    refine ⟨by linarith [hE.A_ge i hi, R.m_pos], ?_, ?_⟩
    · nlinarith [norm_nonneg ((ofAcc T.t st0 mass0).A i)]
    · nlinarith [norm_nonneg ((ofAcc T.t st0 mass0).U i)]

/-- The entering trial state is consistent. -/
theorem init_execOK : ExecOK T (initTileExecStateM T st0 mass0 σ₀) := by
  refine ⟨?_, fun i hi => ?_⟩
  · have h1 : tilePhysOp T (initTileExecStateM T st0 mass0 σ₀) = (ofAcc T.t st0 mass0).op := by
      unfold tilePhysOp MassState.op; rw [init_diag hE σ₀]; rfl
    change _ * (tilePhysOp T (initTileExecStateM T st0 mass0 σ₀))⁻¹ = 1
    rw [h1]; exact Matrix.mul_nonsing_inv _ hE.unit
  · rw [initM_sqrtA]
    refine cSqrt_mul_self ?_
    rw [init_act] at hi
    have h := (init_site hE σ₀ i hi).1
    rw [ofExec_A (by rw [init_act]; exact hi)] at h
    exact norm_pos_iff.1 (by linarith [R.m_pos])

/-- **Preconversion of the whole tile.** -/
theorem init_convStep :
    ConvStep (ofAcc T.t st0 mass0) (ofExec T (initTileExecStateM T st0 mass0 σ₀)) R.η (R.eU K) := by
  have key := init_site hE σ₀
  exact ⟨rfl, rfl, by rw [ofExec, ofAcc_act, ofAcc_act]; exact init_act _ _ _ _,
    by rw [ofExec_diag, init_diag hE σ₀],
    R.η_nn, R.η_le, R.eU_nn K, fun i hi => (key i (by rwa [ofAcc_act] at hi)).2.1,
    fun i hi => (key i (by rwa [ofAcc_act] at hi)).2.2⟩

end Conv

lemma wt_eq_weight {L : ℕ} [NeZero L] (i j : Torus3D L) : torusSpatialWeight L i j = wt i j := rfl

/-- **`RowStep` from a trial whose final records obey the outer bounds.** -/
theorem rowStep_of_run {K : RowConst} {R : RunConst} {T : TileConfig P H s l}
    {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ} (hL : 3 ≤ H.L)
    (hE : EntryOK K R T.t st0 mass0) (σ₀ : Torus3D H.L → Bool) {A_pass : ℝ} (ω : TileOmega P H T)
    (hX : ExitOK K R T st0 mass0 (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω))
    (hrec : GapLoc.RecBound T A_pass 2 (3 / 5) 1 (T.K_0 ∩ st0.activeSet)
      (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω))
    (hKQ : T.K_0 ⊆ T.Q_test) (hN : (T.K_0.card : ℝ) ≤ K.N)
    (hΔ : ∀ a ∈ T.K_0, ∀ b ∈ T.K_0, dR a b ≤ K.Δ)
    (hAout : K.g₀ + A_pass ≤ K.A_out) :
    RowStep K (ofAcc T.t st0 mass0) (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω))
      (T.preconvSet st0 ∪ (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).editedSet) T.Q_test
      (2 * K.t ^ Freedman.sPar + R.convErrU K)
      (2 * K.t ^ (1 + Freedman.deltaPar) * K.t ^ (Freedman.kPar / 4) + R.convErrH)
      (3 / 5 * K.t ^ colorDefectExp P (l + 1) + R.convErrS K)
      (2 * K.t ^ Freedman.sPar + R.convErrW) := by
  set ini := initTileExecStateM T st0 mass0 σ₀ with hini
  set fin := runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω with hfin
  set M := ofAcc T.t st0 mass0 with hM
  have hTr : Tracked T ini fin := tracked_runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω
  have hK0 : T.preconvSet st0 ∪ fin.editedSet ⊆ T.K_0 :=
    preconv_union_edit_sub_K0 T st0 mass0 σ₀ A_pass T.numSlots ω
  have hiact : ini.curSt.activeSet = st0.activeSet := init_act T st0 mass0 σ₀
  have hiok : ExecOK T ini := init_execOK hE σ₀
  have hconv := init_convStep hE σ₀
  have hSact : T.preconvSet st0 ∪ fin.editedSet ⊆ st0.activeSet :=
    Finset.union_subset (preconvSet_subset_active T st0) (hiact ▸ hTr.edit_act)
  have hMact : M.act = st0.activeSet := ofAcc_act _ _ _
  have hFact : (ofExec T fin).act = fin.curSt.activeSet := ofAcc_act _ _ _
  have hf : ∀ i ∈ (ofExec T fin).act, i ∈ fin.curSt.activeSet ∧ i ∈ ini.curSt.activeSet ∧
      i ∈ M.act := fun i hi => by
    rw [hFact] at hi; exact ⟨hi, hTr.act hi, by rw [hMact, ← hiact]; exact hTr.act hi⟩
  have hMM : ∀ i ∈ M.act, i ∈ st0.activeSet := fun i hi => by rwa [hMact] at hi
  have hr : T.rExp - P.d_col = colorDefectExp P (l + 1) := by
    unfold TileConfig.rExp colorDefectExp; push_cast; ring
  have hMt : M.t = K.t := hE.t_eq
  have hMt0 : 0 ≤ M.t := by rw [hMt]; exact K.ht.le
  refine ⟨hTr.E_eq, rfl, hK0.trans hKQ, by rw [hMact]; exact hSact, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_union, not_or] at hi
    obtain ⟨h1, h2⟩ := hTr.off i hi.2
    have hs : fin.curSt.site i = st0.site i := by
      rw [h1]
      change (if i ∈ T.preconvSet st0 then _ else st0.site i) = _
      rw [ite_eq_right hi.1]
    have hmem : i ∈ fin.curSt.activeSet ↔ i ∈ st0.activeSet := by
      simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and, hs]
    refine ⟨?_, ?_⟩
    · change MassState.CoreEq (fin.curSt.site i) (st0.site i)
      rw [hs]; exact MassState.CoreEq.refl _
    · change (if i ∈ fin.curSt.activeSet then fin.portMass i else 0) =
        if i ∈ st0.activeSet then mass0 i else 0
      rw [h2, hini, initM_portMass]
      by_cases hia : i ∈ st0.activeSet
      · rw [ite_eq_left (hmem.2 hia), ite_eq_left hia]
      · rw [ite_eq_right (fun h => hia (hmem.1 h)), ite_eq_right hia]
  · intro i hi
    rw [ofExec_diag]; exact hX.diag i hi
  · intro a ha b hb
    rw [ofExec_res hX.ok.hHG]
    have h1 := hTr.G a b
    have h2 := hrec.passU a (Finset.mem_inter.2 ⟨hK0 ha, hSact ha⟩) b
      (Finset.mem_inter.2 ⟨hK0 hb, hSact hb⟩)
    have h3 := hE.decay a (hSact ha) b (hSact hb)
    rw [← hconv.res_eq, ofExec_res hiok.hHG] at h3
    have h4 : fin.fullG a b = ini.fullG a b + fin.recPassUnw a b := by rw [h1]; ring
    rw [h4]
    exact (norm_add_le _ _).trans (by linarith)
  · intro i hiS hi
    have hi' := (hf i hi).1
    obtain ⟨h1, h2, h3⟩ := (hX.site i hiS).coord hi'
    refine ⟨h1, h2, ?_⟩
    change K.c ≤ (if i ∈ fin.curSt.activeSet then fin.portMass i else 0) * T.t *
      (fin.curSt.site i).rExact.im
    rw [ite_eq_left hi']; exact h3
  · exact (Nat.cast_le.2 (Finset.card_le_card hK0)).trans hN
  · exact fun a ha b hb => hΔ a (hK0 ha) b (hK0 hb)
  · intro i hiQ hi
    obtain ⟨h1, h2, h3⟩ := hf i hi
    have h4 := hrec.U i hiQ
    rw [hTr.U i h1, ← ofExec_U hX.ok.hHG h1, ← ofExec_U hiok.hHG h2, hE.t_eq] at h4
    have h5 := hconv.lag (fun k hk => hE.lag_le k (hMM k hk)) h3
    have h6 := norm_sub_norm_le ((ofExec T fin).U i) ((ofExec T ini).U i)
    unfold RunConst.convErrU; linarith
  · intro i hiQ hi
    obtain ⟨h1, h2, h3⟩ := hf i hi
    have h4 := (le_abs_self _).trans (hrec.H4 i hiQ)
    rw [hTr.H4 i h1, hX.ok.H4_eq h1, hiok.H4_eq h2] at h4
    have h5 := hconv.fourth h3 (hE.fourth_le i (hMM i h3))
    unfold TileConfig.Hscale at h4
    rw [hE.t_eq] at h4
    unfold RunConst.convErrH; linarith
  · intro i hiQ hi
    obtain ⟨h1, h2, h3⟩ := hf i hi
    have h4 := hrec.S i hiQ
    rw [hTr.S i h1, hX.ok.S2_eq h1, hiok.S2_eq h2, hr, hE.t_eq] at h4
    have hF := rowF_le hL hE.unit K.hc hMt0 K.hMA
      (fun k hk => (hE.coord k hk).1) (fun k hk => (hE.coord k hk).2.2) h3
      (hE.green_le i (hMM i h3))
    have h5 := hconv.defect hMt0 (fun k hk => hE.lag_le k (hMM k hk)) R.Λ_nn h3 hF
    rw [show (ofAcc T.t st0 mass0).t = K.t from hE.t_eq] at h5
    unfold RunConst.convErrS; linarith
  · intro i hiQ j hjQ hi hj hij
    obtain ⟨h1, h2, h3⟩ := hf i hi
    obtain ⟨h1', h2', h3'⟩ := hf j hj
    have h4 := hrec.W i hiQ j hjQ
    have hw := wt_nonneg i j
    rw [hTr.W i h1 j h1', wt_eq_weight, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw,
      hE.t_eq] at h4
    have h5 := hconv.pair h3 h3' (hE.pair_le i (hMM i h3) j (hMM j h3') hij)
    have h6 := mul_le_mul_of_nonneg_left
      (norm_sub_norm_le (tilePhysW T fin i j) (tilePhysW T ini i j)) hw
    rw [hX.ok.W_eq h1 h1' hij]
    rw [hiok.W_eq h2 h2' hij] at h5
    unfold RunConst.convErrW; linarith

end

end Anderson3D.GapALegal
