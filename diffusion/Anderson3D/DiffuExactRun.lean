import Anderson3D.DiffuExactLoc
import Anderson3D.VarStepBasic
import Anderson3D.AugRunMeas

/-!
# Local approximation of the exact records along a sequence of horizons

* `locR_congr`, `locG_congr` : the local field at `y` reads the records in the ball of radius `(M + 1) R`, the local entries at
  `x` those in the ball of radius `(M + 2) R`.
* `box_inv_bound` : all entries of the inverse on a trimmed box are bounded, terminal sites included, by a number which depends
  on the number of sites of the box and on the constants; every energy of the band.
* `LocGood`, `LocTame` : the approximation, and the bounds along the iteration which make the local field a tame function.
* **`exists_loc_run`** : both for the state `finSt` after stage `j` of the finished runs of a sequence of horizons, for every
  sample and every energy of the band off the cuts of the run.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.DiffuEx

open scoped BigOperators Matrix Topology
open Set Filter
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.GapALegal Anderson3D.GapCRow
open Anderson3D.SweepReset Anderson3D.GapAReset2 Anderson3D.GapLoc Anderson3D.Stage0Discharge
open Anderson3D.GapC Anderson3D.OrdinaryTile.GapAPre Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair3 Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.Bdry Anderson3D.AugSweep Anderson3D.GapCCore Anderson3D.AdaptiveHeat Anderson3D.HeatScores
open AndersonTools

noncomputable section

variable {L : ℕ} [NeZero L]

/-! ## 1. What is read -/

theorem locR_congr (hL : 3 ≤ L) {S S' : GlobalStageState L} (ht : S.t = S'.t) (hE : S.E = S'.E) (R M : ℕ) (y : Torus3D L)
    (h : ∀ v ∈ l1B y ((M + 1) * R), S.site v = S'.site v) : locR S R M y = locR S' R M y := by
  have key : ∀ k ≤ M, ∀ x ∈ l1B y ((M - k) * R),
      (resetBoxMap (fun x => l1B x R) S)^[k] (fun i => (S.site i).rStored) x =
        (resetBoxMap (fun x => l1B x R) S')^[k] (fun i => (S'.site i).rStored) x := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      have := h x (l1B_mono (Nat.mul_le_mul_right _ (by omega)) hx)
      change (S.site x).rStored = (S'.site x).rStored
      rw [this]
    | succ k ih =>
      intro hk x hx
      have hxb : ∀ v ∈ l1B x R, v ∈ l1B y ((M - k) * R) := fun v hv => by
        have := l1B_trans hx hv
        rwa [← Nat.succ_mul, show (M - (k + 1)).succ = M - k by omega] at this
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        resetBoxMap_env hL (fun x => l1B x R) ht hE _ (self_mem_l1B x _) fun v hv =>
          h v (l1B_mono (Nat.mul_le_mul_right _ (by omega)) (hxb v hv))]
      exact resetBoxMap_congr hL _ S' (ih (by omega) x (hxb x (self_mem_l1B x _)))
        fun v hv => ih (by omega) v (hxb v hv)
  exact key M le_rfl y (self_mem_l1B y _)

theorem locG_congr (hL : 3 ≤ L) {S S' : GlobalStageState L} (ht : S.t = S'.t) (hE : S.E = S'.E) (R M : ℕ) (x y : Torus3D L)
    (h : ∀ v ∈ l1B x ((M + 2) * R), S.site v = S'.site v) : locG S R M x y = locG S' R M x y := by
  have h1 : ∀ v ∈ l1B x R, S.site v = S'.site v := fun v hv =>
    h v (l1B_mono (Nat.le_mul_of_pos_left R (by omega)) hv)
  have h2 : ∀ v ∈ l1B x R, locR S R M v = locR S' R M v := fun v hv =>
    locR_congr hL ht hE R M v fun w hw => h w (by
      have := l1B_trans hv hw
      rwa [show R + (M + 1) * R = (M + 2) * R by ring] at this)
  unfold locG
  rw [boxRes_withR hL, boxRes_withR hL, trimBox_congr h1, hE]
  have hm := cutMat_congr (Q := trimBox (l1B x R) S') S'.E
    (y := (withR S (locR S R M)).physDiag) (y' := (withR S' (locR S' R M)).physDiag)
    fun v hv => diag_congr ht (h1 v (trimBox_sub _ _ hv)) (h2 v (trimBox_sub _ _ hv))
  unfold cutExt; rw [hm]

/-! ## 2. Bounds of box inverses, all entries -/

/-- Bound of the inverse on a box with at most `n` sites. -/
def boxBd (n b W c : ℝ) : ℝ :=
  2 * (√n * W ^ (⌈2 * b⌉₊ + 1)) + (√n * W ^ (⌈2 * b⌉₊ + 1)) ^ 2 / c

theorem box_inv_bound (S : GlobalStageState L) {b c Ca Cr W : ℝ} (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < L)
    (hb : 0 ≤ b) (hc : 0 < c) (hCa : 0 ≤ Ca) (hCr : 0 ≤ Cr) (hW : Ca + Cr + 12 ≤ W)
    (hmet : ∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L S.terminalSet x z)
    (ht : 0 ≤ S.t) (ht1 : S.t ≤ 1) (hE : |S.E| ≤ 6) (ha : ∀ i, |(S.site i).a| ≤ Ca) (B : Finset (Torus3D L)) {n : ℕ}
    (hB : B.card ≤ n) (r : Torus3D L → ℂ) (hr : ∀ i ∈ S.activeSet, c ≤ S.t * (r i).im)
    (hrn : ∀ i ∈ S.activeSet, ‖r i‖ ≤ Cr) :
    IsUnit (cutSchrodingerMat L (trimBox B S) (withR S r).physDiag S.E).det ∧
      ∀ i j, ‖(cutSchrodingerMat L (trimBox B S) (withR S r).physDiag S.E)⁻¹ i j‖ ≤ boxBd n b W c := by
  classical
  have hL3 : 3 ≤ L := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = trimBox B S := ⟨_, rfl⟩
  have hdA : ∀ i, i ∈ S.activeSet → (withR S r).physDiag i = ((S.site i).a : ℂ) - (S.t : ℂ) * r i := fun i hi =>
    physDiag_active (st := withR S r) hi
  have hdT : ∀ i, i ∉ S.activeSet → (withR S r).physDiag i = ((S.site i).a : ℂ) := fun i hi =>
    physDiag_terminal (st := withR S r) hi
  have hsub : Q \ (Q.filter (· ∈ S.activeSet)) ⊆ S.terminalSet := fun i hi => by
    rw [S.terminalSet_eq_compl_activeSet, Finset.mem_compl]
    exact fun h => (Finset.mem_sdiff.1 hi).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hi).1, h⟩)
  have hna : ∀ i ∈ Q, i ∉ Q.filter (· ∈ S.activeSet) → i ∉ S.activeSet := fun i hi h h' =>
    h (Finset.mem_filter.2 ⟨hi, h'⟩)
  obtain ⟨G, hG1, hG2, hG3⟩ := cutBox_apriori_resolvent_bound Q (Q.filter (· ∈ S.activeSet)) (Finset.filter_subset _ _)
    (withR S r).physDiag S.E (c_D := c) (t := 1) (C_y := Ca + Cr) (B_met := b) hc one_pos (by positivity) hb (by omega)
    (fun x hx hxA w hadj => by
      by_contra hw
      rw [hQ] at hx hw
      exact hna x (hQ ▸ hx) hxA (trim_no_cut hL3 B S hx hw hadj).1)
    (fun x _ => by
      by_cases hx : x ∈ S.activeSet
      · rw [hdA x hx]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real]; exact ha x
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans (hrn x hx)
      · rw [hdT x hx, Complex.norm_real]; exact (ha x).trans (by linarith))
    (fun x hx hxA => by rw [hdT x (hna x hx hxA)]; exact Complex.ofReal_im _)
    (fun x hx => by
      have hx' := (Finset.mem_filter.1 hx).2
      rw [hdA x hx', mul_one]; simpa using hr x hx')
    (fun x z => by
      have h1 := (hmet x z).trans (GapC.collapsedDist_antitone hL3 hsub x z)
      linarith)
  rw [← hQ]
  have hU : IsUnit (cutSchrodingerMat L Q (withR S r).physDiag S.E).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ hG1)
  refine ⟨hU, fun i j => ?_⟩
  rw [Matrix.inv_eq_right_inv hG1]
  refine (norm_entry_le_of_opNormLe hG3 i j).trans ?_
  have hcard : (Q.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_card (by rw [hQ]; exact trimBox_sub B S)).trans hB
  have h1 : √(Q.card : ℝ) * (Ca + Cr + |S.E| + 6) ^ (⌈2 * b⌉₊ + 1) ≤ √n * W ^ (⌈2 * b⌉₊ + 1) := by
    refine mul_le_mul (Real.sqrt_le_sqrt hcard) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
      (Real.sqrt_nonneg _)
  have h0 : 0 ≤ √(Q.card : ℝ) * (Ca + Cr + |S.E| + 6) ^ (⌈2 * b⌉₊ + 1) := by positivity
  unfold boxBd
  rw [mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_two)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) hc.le)

/-! ## 3. The two properties -/

/-- The local field and the local entries are within `ε` of the exact ones. -/
structure LocGood (S : GlobalStageState L) (R M : ℕ) (ε : ℝ) : Prop where
  field : ∀ y ∈ S.activeSet, ‖locR S R M y - (S.site y).rExact‖ ≤ ε
  entry : ∀ x ∈ S.activeSet, ∀ y ∈ S.activeSet, ‖locG S R M x y - S.fullRes x y‖ ≤ ε

/-- Bounds at every step `k ≤ M` of the iteration. The boxes are those of the iteration and those of `locG`. -/
structure LocTame (S : GlobalStageState L) (R M : ℕ) (c K : ℝ) : Prop where
  im : ∀ k ≤ M, ∀ y ∈ S.activeSet, c ≤ (locR S R k y).im
  norm : ∀ k ≤ M, ∀ y ∈ S.activeSet, ‖locR S R k y‖ ≤ K
  reA : ∀ k ≤ M, ∀ y ∈ S.activeSet, (S.site y).kind = .coupled →
    1 / 2 ≤ (Replay.A_coupled (S.site y).a S.t (locR S R k y)).re
  ell : ∀ y ∈ S.activeSet, 1 / 4 ≤ (S.site y).ℓ ∧ (S.site y).ℓ ≤ 4
  unit : ∀ k ≤ M, ∀ x, IsUnit (cutSchrodingerMat L (trimBox (l1B x R) S) (withR S (locR S R k)).physDiag S.E).det
  inv : ∀ k ≤ M, ∀ x i j,
    ‖(cutSchrodingerMat L (trimBox (l1B x R) S) (withR S (locR S R k)).physDiag S.E)⁻¹ i j‖ ≤ K

/-- Local value of `A_y`. -/
def locA (S : GlobalStageState L) (R M : ℕ) (y : Torus3D L) : ℂ :=
  if (S.site y).kind = .coupled then Replay.A_coupled (S.site y).a S.t (locR S R M y) else ((S.site y).ℓ : ℂ)

lemma LocGood.siteA {S : GlobalStageState L} {R M : ℕ} {ε M_a C : ℝ} (h : LocGood S R M ε) (ht : 0 < S.t) (ht1 : S.t ≤ 1)
    (hε : 0 ≤ ε) {y : Torus3D L} (hy : y ∈ S.activeSet) (ha : |(S.site y).a| ≤ M_a) (hr : ‖(S.site y).rExact‖ ≤ C)
    (hl : ‖locR S R M y‖ ≤ C) : ‖locA S R M y - S.siteA y‖ ≤ (2 * M_a + 2 * C) * ε := by
  unfold locA GlobalStageState.siteA
  by_cases hk : (S.site y).kind = .coupled
  · rw [ite_eq_left hk, ite_eq_left hk]
    exact A_stored_close ht ht1 ha hr hl (h.field y hy)
  · rw [ite_eq_right hk, ite_eq_right hk, sub_self, norm_zero]
    have h1 := (abs_nonneg _).trans ha
    have h2 := (norm_nonneg _).trans hr
    positivity

lemma locHyp_of_legal {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool} {S : GlobalStageState H.L}
    (h : LegalStageBoundary P H η S) (hTT : IsUnit (termBlockReal S).det) :
    LocHyp S P.c_r P.c_A (diagC P) P.C_A P.M_aux P.C_r P.ρ_shift P.C_met where
  three := by have := H.hL_ge8; omega
  t_pos := by rw [h.t_eq]; exact H.clock_pos _
  ell := fun i hi => P.hcell_pos.trans_le (h.ell_bounds i hi).1
  term := hTT
  coords := GapCCore.resetCoords_of_legal h
  met := h.collapsed_metric
  root := h.exact_reset
  stored := h.stored_prec

/-! ## 4. The runs -/

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- The terminal block of a stage of the finished run is invertible off the cuts of the run up to this stage. -/
theorem finSt_term {k : Consts3 ha hab hb} (R : Rows k) (z : Hz k) (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m) {E : ℝ}
    (hE : E ∈ Ioo z.P.u z.P.v) (hc : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω n hn).cuts : Set ℝ)) :
    IsUnit (termBlockReal (finSt R z ω n hn E)).det := by
  have e := fin3_eq (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z)
    (R.dag z) (R.hDag z).mid ω n hn
  have key : ∀ N : StageExecAcc z.P z.H (fullOmegaTrueSign ω) n,
      N = (run3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) ω
        n hn).toStageExecAcc → E ∉ (N.cuts : Set ℝ) → IsUnit (termBlockReal (N.state E)).det := by
    rintro _ rfl hc
    cases n with
    | zero =>
      have h : (initStageState z.P z.H z.S0 E).terminalSet = ∅ := by
        simp [GlobalStageState.terminalSet, initStageState]
      have h' : IsEmpty {i // i ∈ (initStageState z.P z.H z.S0 E).terminalSet} := by rw [h]; infer_instance
      have h2 : IsUnit (termBlockReal (initStageState z.P z.H z.S0 E)).det := by
        rw [Matrix.det_isEmpty]; exact isUnit_one
      exact h2
    | succ m => exact (run_stageView _ _ _ _ _ _ _ ω m hn hE hc).term (R.hLocal z) hE
  exact key _ e hc

/-- **Exact records along a sequence of horizons.**  After the stage `j`, whose clock tends to `σ² q*^j`, the exact field
and the exact entries are uniform limits of the local functions `locR`, `locG` of the stored records, with bounds along the
iteration.  `R` and `M` do not depend on the horizon; the statement holds for every sample and every energy off the cuts. -/
theorem exists_loc_run (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ t₀ c : ℝ, 0 < t₀ ∧ 0 < c ∧ ∀ {X : VarStep.Extra ha hab hb} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {Z : Set ℝ}
      (S : VarStep.HorSeq X D N β qs σ t₁ kf Z), β < 1 → 0 < σ → ∀ j : ℕ, σ ^ 2 * qs ^ j ≤ t₀ → ∀ ε : ℝ, 0 < ε →
      ∃ R₀ M : ℕ, ∀ R : ℕ, R₀ ≤ R → ∃ K : ℝ, ∀ᶠ n in atTop, ∀ (hj : j ≤ (S.z n).H.m) (ω : (S.z n).Om) (E : ℝ),
        E ∈ Ioo (S.z n).P.u (S.z n).P.v →
        E ∉ ((repairedRun (S.z n).P (S.z n).H (S.z n).S0 ((S.R n).inp (S.z n)) ω j hj).cuts : Set ℝ) →
        LocGood (finSt (S.R n) (S.z n) ω j hj E) R M ε ∧ LocTame (finSt (S.R n) (S.z n) ω j hj E) R M c K := by
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : ScaleParams, P₀ = bandRef ha hab hb (7 / 8) (by norm_num) (by norm_num) 4096 (by norm_num) :=
    ⟨_, rfl⟩
  have hcr := P₀.hcr_pos
  have hCr : 0 < P₀.C_r := P₀.hcr_pos.trans_le P₀.hcr_le
  have hMa := P₀.hMaux_pos
  obtain ⟨η, hη⟩ : ∃ η, η = min (min 1 (P₀.c_r / 2)) (1 / (6 * (2 * P₀.M_aux + 2 * (P₀.C_r + 1)))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by rw [hη]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ P₀.c_r / 2 := by rw [hη]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : (2 * P₀.M_aux + 2 * (P₀.C_r + 1)) * η ≤ 1 / 6 := by
    have h1 : η ≤ 1 / (6 * (2 * P₀.M_aux + 2 * (P₀.C_r + 1))) := by rw [hη]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  obtain ⟨t₀, ht₀, ht₀5, H⟩ := exists_loc P₀.c_r P₀.c_A (diagC P₀) P₀.C_A P₀.M_aux P₀.C_r P₀.ρ_shift P₀.C_met η
    P₀.hcr_pos P₀.hcA_pos (diagC_pos P₀).le (P₀.hcA_pos.le.trans P₀.hcA_le) P₀.hMaux_pos.le hCr.le
    (by linarith [P₀.hρ_lo]) P₀.hρ_lt1 P₀.hCmet_pos.le hη0
  refine ⟨3 / 4 * t₀, P₀.c_r / 2, by positivity, by positivity, ?_⟩
  intro X D N β qs σ t₁ kf Z S hβ hσ j hj₀ ε hε
  have hT := S.clock_lim_pos hσ j
  have hlim := S.clock_lim hβ j
  generalize σ ^ 2 * qs ^ j = T at hj₀ hT hlim
  obtain ⟨R₀, M, HM⟩ := H (2 / 3 * T) (by positivity) (by linarith) ε hε
  obtain ⟨bb, hbb⟩ : ∃ bb, bb = P₀.C_met * (2 / 3 * T) ^ (-(103 / 100 : ℝ)) := ⟨_, rfl⟩
  have hbb0 : 0 ≤ bb := by rw [hbb]; have := P₀.hCmet_pos; positivity
  rw [← hbb] at HM
  refine ⟨R₀, M, fun R hR => ⟨max (P₀.C_r + 1) (boxBd (((2 * R + 1) ^ 3 : ℕ) : ℝ) bb (P₀.M_aux + 6 + (P₀.C_r + 1) + 12)
    (2 / 3 * T * (P₀.c_r / 2))), ?_⟩⟩
  have hside : ∀ᶠ n in atTop, (4 * (Nat.ceil (2 * bb) + 2) + 2 : ℕ) < (S.z n).H.L := by
    filter_upwards [S.side_big.eventually_gt_atTop ((4 * (Nat.ceil (2 * bb) + 2) + 2 : ℕ) : ℝ)] with n hn
    have h1 : (S.z n).H.clock (S.z n).H.m ^ 4 ≤ 1 := pow_le_one₀ ((S.z n).H.clock_pos _).le ((S.z n).H.clock_le_one _)
    have h2 := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (S.z n).H.L) h1
    exact_mod_cast hn.trans_le h2
  filter_upwards [hside, hlim.eventually_const_le (show 2 / 3 * T < T by linarith),
    hlim.eventually_le_const (show T < 2 * (2 / 3 * T) by linarith)] with n hL h1 h2 hj ω E hE hc
  obtain ⟨hst, hleg⟩ := VarStep.finSt_legal (S.R n) (S.z n) ω j hj hE hc
  have hTT := finSt_term (S.R n) (S.z n) ω j hj hE hc
  have hyp := locHyp_of_legal hleg hTT
  generalize finSt (S.R n) (S.z n) ω j hj E = Q at hst hleg hTT hyp
  have hQt : Q.t = (S.z n).H.clock j := by rw [hleg.t_eq, hst]
  rw [← hQt] at h1 h2
  -- the constants of the band do not depend on the horizon
  have e1 : (S.z n).P.c_r = P₀.c_r := by rw [hP₀]; rfl
  have e2 : (S.z n).P.c_A = P₀.c_A := by rw [hP₀]; rfl
  have e3 : (S.z n).P.C_A = P₀.C_A := by rw [hP₀]; rfl
  have e4 : (S.z n).P.M_aux = P₀.M_aux := by rw [hP₀]; rfl
  have e5 : (S.z n).P.C_r = P₀.C_r := by rw [hP₀]; rfl
  have e6 : (S.z n).P.ρ_shift = P₀.ρ_shift := by rw [hP₀]; rfl
  have e7 : (S.z n).P.C_met = P₀.C_met := by rw [hP₀]; rfl
  have e8 : diagC (S.z n).P = diagC P₀ := by unfold diagC; rw [e2, e5]
  have e9 : (S.z n).P.c_ell = 1 / 4 := rfl
  have e10 : (S.z n).P.C_ell = 4 := rfl
  rw [e1, e2, e3, e4, e5, e6, e7, e8] at hyp
  obtain ⟨p1, p2, p3⟩ := HM R hR _ Q hyp h1 h2 hL
  have ht0 := hyp.t_pos
  have ht1 : Q.t ≤ 1 := by rw [hQt]; exact (S.z n).H.clock_le_one _
  have hco := hyp.coords
  have hfn : ∀ k ≤ M, ∀ y ∈ Q.activeSet, ‖locR Q R k y‖ ≤ P₀.C_r + 1 := fun k hk y hy => by
    have h3 := norm_add_le (Q.site y).rExact (locR Q R k y - (Q.site y).rExact)
    rw [add_sub_cancel] at h3
    exact h3.trans (add_le_add (hco.hr_hi y hy) ((p1 k hk y hy).trans hη1))
  have him : ∀ k ≤ M, ∀ y ∈ Q.activeSet, P₀.c_r / 2 ≤ (locR Q R k y).im := fun k hk y hy => by
    have h3 := (Complex.abs_im_le_norm _).trans ((p1 k hk y hy).trans hη2)
    rw [Complex.sub_im, abs_le] at h3
    linarith [hco.hr_im y hy]
  have haa : ∀ i, |(Q.site i).a| ≤ P₀.M_aux + 6 := fun i => by
    by_cases hi : i ∈ Q.activeSet
    · exact (hco.ha_hi i hi).trans (by linarith)
    · have hi' : i ∈ Q.terminalSet := by rw [Q.terminalSet_eq_compl_activeSet, Finset.mem_compl]; exact hi
      rw [hleg.term_true i hi', abs_mul, abs_signVal, mul_one, abs_of_pos (S.z n).P.hσ0]
      linarith [(S.z n).P.hσ6]
  have hEE : |Q.E| ≤ 6 := abs_le.2 ⟨by linarith [hleg.E_mem.1, (S.z n).P.hu_gt], by linarith [hleg.E_mem.2, (S.z n).P.hv_lt]⟩
  have hmet : ∀ x z : Torus3D (S.z n).H.L, (torusL1Dist (S.z n).H.L x z : ℝ) / 2 - bb ≤
      collapsedDist (S.z n).H.L Q.terminalSet x z := fun x z => by
    refine le_trans ?_ (hyp.met x z)
    have h3 : Q.t ^ (-(103 / 100 : ℝ)) ≤ (2 / 3 * T) ^ (-(103 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
    rw [hbb]; linarith [mul_le_mul_of_nonneg_left h3 P₀.hCmet_pos.le]
  have hbox := fun k (hk : k ≤ M) (x : Torus3D (S.z n).H.L) => box_inv_bound Q (b := bb) (c := 2 / 3 * T * (P₀.c_r / 2))
    (Ca := P₀.M_aux + 6) (Cr := P₀.C_r + 1) hL hbb0 (by positivity) (by positivity) (by positivity) le_rfl hmet ht0.le ht1 hEE haa
    (l1B x R) (card_torus_l1_ball_le x R) (locR Q R k)
    (fun i hi => mul_le_mul h1 (him k hk i hi) (by positivity) ht0.le) (hfn k hk)
  refine ⟨⟨p2, p3⟩, him, fun k hk y hy => (hfn k hk y hy).trans (le_max_left _ _), fun k hk y hy hkc => ?_,
    fun y hy => ?_, fun k hk x => (hbox k hk x).1, fun k hk x i i' => ((hbox k hk x).2 i i').trans (le_max_right _ _)⟩
  · have h3 := (hleg.A_bounds y hy).2.2
    unfold GlobalStageState.siteA at h3
    rw [ite_eq_left hkc] at h3
    have h4 := A_stored_close ht0 ht1 (hco.ha_hi y hy) ((hco.hr_hi y hy).trans (by linarith : P₀.C_r ≤ P₀.C_r + 1))
      (hfn k hk y hy) (p1 k hk y hy)
    unfold convA at h4
    have h5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h3)).1
    have h6 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (h4.trans hη3))).1
    rw [Complex.sub_re] at h5 h6
    rw [Complex.one_re] at h5
    linarith
  · have h3 := hleg.ell_bounds y hy
    rwa [e9, e10] at h3

end

end Anderson3D.DiffuEx
