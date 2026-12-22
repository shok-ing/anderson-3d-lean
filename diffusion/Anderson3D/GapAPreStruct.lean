import Anderson3D.GapAPreCore
import Anderson3D.GapAPreCoord

/-!
# Part A, prestates: structural induction along a tile

`struct_prefix`: at every unstopped prefix of `runTilePrefixM`, the site description `StInv`, the
matrix identities `MatCore` and the passive bounds `Passive` hold. Inputs: the same three facts at
entry, the entry coordinates with a margin (`EntryCoord`), and smallness of `λ` and `t` against
constants (`TileSmall`). The passive bound at a prefix is the stop rule itself. Nothing is assumed
about the replies: the statement holds for every sample `ω`, possible as a history or not.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open AndersonTools

open private bfsCascade_root_and_unmarked from Anderson3D.TileMatrixMoments

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- The passive bounds tested by the stopping rule, at the sites of `K_0` that are active at the
entry of the trial (`pre` is the entry data). Sites that were installed by earlier tiles may lie in
the finite set `K_0`; nothing is claimed there. -/
def Passive (A_pass : ℝ) (pre : Torus3D H.L → SiteData) (st : TileExecState P H T) : Prop :=
  ∀ i ∈ T.K_0, (pre i).kind ≠ .terminal → ∀ j ∈ T.K_0, (pre j).kind ≠ .terminal →
    ‖st.fullG i j‖ ≤ 2 * A_pass ∧
    ((i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet) →
      torusSpatialWeight H.L i j * ‖st.fullG i j‖ ≤ 2 * A_pass)

/-- Auxiliary drift constant along the sweep. -/
def cAux (P : ScaleParams) (C0 : ℝ) : ℝ := C0 + P.C_A + 1

/-- Size of the diagonal change at a site that does not reverse, in units of `√t`. -/
def cShift (P : ScaleParams) (C0 : ℝ) : ℝ := cAux P C0 + 1 + P.C_r

/-- Smallness of `λ` and of the clock against constants. -/
structure TileSmall (T : TileConfig P H s l) (A_pass C0 : ℝ) : Prop where
  den_cpl : 2 * H.lam * (P.C_A * (2 * A_pass) + P.C_r) ≤ 1 / 2
  den_aux : Real.sqrt T.t * (1 + P.C_r / P.c_A) * (P.C_A * (2 * A_pass)) ≤ 1 / 2
  casc : 2 * A_pass * ((T.B_cap : ℝ) * (2 * H.lam) +
    (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) * (cShift P C0 * Real.sqrt T.t)) ≤ 1 / 2

lemma tileSiteA_eq_siteAv (st : TileExecState P H T) (i : Torus3D H.L) :
    tileSiteA T st i = siteAv (H.clock s) (st.curSt.site i) (st.portMass i) := rfl

lemma one_add_ne_zero {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : 1 + z ≠ 0 := by
  intro h0
  have : z = -1 := by linear_combination h0
  rw [this, norm_neg, norm_one] at h; norm_num at h

lemma t_le_sqrt (T : TileConfig P H s l) : T.t ≤ Real.sqrt T.t := by
  have h1 : Real.sqrt T.t ≤ 1 := Real.sqrt_le_one.mpr T.t_le_one
  nlinarith [Real.mul_self_sqrt T.t_pos.le, Real.sqrt_nonneg T.t]

/-- **Diagonal change of an installed site.** For an active site which is coupled or not pending,
the installation of the reply `b` changes the diagonal by `O(√t)` if `b` is the saved sign and by at
most `2λ + O(√t)` otherwise. -/
theorem install_shift_le {cr cA C1 : ℝ} {st : TileExecState P H T} {z : Torus3D H.L}
    (h : SiteOK P H s cr P.C_r cA P.C_A C1 (st.savedSign z) (st.curSt.site z) (st.portMass z))
    (hC1 : 0 ≤ C1) (hnt : (st.curSt.site z).kind ≠ .terminal)
    (hp : (st.curSt.site z).kind = .auxiliary → (st.curSt.site z).pending = false) (b : Bool) :
    ‖((P.σ * Anderson3D.signVal b : ℝ) : ℂ) - tilePhysDiag T st z‖ ≤
      (if b = st.savedSign z then 0 else 2 * H.lam) + (C1 + 1 + P.C_r) * Real.sqrt T.t := by
  have hsr := sigma_sub_reportMag_le H T.hs_lt
  have hst := Real.sqrt_nonneg T.t
  have hdiag : tilePhysDiag T st z = ((st.curSt.site z).a : ℂ) -
      ((st.portMass z * T.t : ℝ) : ℂ) * (st.curSt.site z).rExact := by
    unfold tilePhysDiag
    cases hk : (st.curSt.site z).kind with
    | terminal => exact absurd hk hnt
    | coupled => rfl
    | auxiliary => rfl
  have hk_le : (st.curSt.site z).clockIdx ≤ H.m :=
    h.clock.elim (fun h => by rw [h]; exact T.hs_lt.le) (fun h => by rw [h]; exact T.hs_lt)
  have hclk : H.clock (st.curSt.site z).clockIdx ≤ T.t := by
    rcases h.clock with h | h
    · rw [h]; exact le_rfl
    · rw [h, clock_succ]
      exact mul_le_of_le_one_left (H.clock_pos s).le P.hq_lt1.le
  set rep := siteRep P H (st.savedSign z) (st.curSt.site z) with hrep
  have h1 : |P.σ * Anderson3D.signVal (st.savedSign z) - rep| ≤ Real.sqrt T.t := by
    have he : P.σ * Anderson3D.signVal (st.savedSign z) - rep = Anderson3D.signVal (st.savedSign z) *
        (P.σ - Replay.reportMag P.σ P.q H.m (st.curSt.site z).clockIdx) := by
      rw [hrep]; unfold siteRep Replay.reportVal; ring
    rw [he, abs_mul, abs_signVal, one_mul,
      abs_of_nonneg (sub_nonneg.mpr (hsr.2.2.1 _ hk_le).1)]
    exact (hsr.2.2.1 _ hk_le).2.trans (Real.sqrt_le_sqrt hclk)
  have h2 : |(st.curSt.site z).a - rep| ≤ C1 * Real.sqrt T.t := by
    cases hk : (st.curSt.site z).kind with
    | terminal => exact absurd hk hnt
    | coupled => rw [h.rep hk, sub_self, abs_zero]; positivity
    | auxiliary => exact h.aux hk (hp hk)
  have h3 : |P.σ * Anderson3D.signVal b - P.σ * Anderson3D.signVal (st.savedSign z)| ≤
      if b = st.savedSign z then 0 else 2 * H.lam := by
    split_ifs with hb
    · rw [hb, sub_self, abs_zero]
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_signVal, abs_signVal, abs_of_pos P.hσ0]
      linarith [hsr.1]
  have hm0 : 0 ≤ st.portMass z := P.hq0.le.trans h.mass_lo
  have h4 : ‖((st.portMass z * T.t : ℝ) : ℂ) * (st.curSt.site z).rExact‖ ≤
      P.C_r * Real.sqrt T.t := by
    rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg hm0 T.t_pos.le), mul_comm]
    refine mul_le_mul h.r_hi ?_ (mul_nonneg hm0 T.t_pos.le) (C_r_pos P).le
    exact (mul_le_of_le_one_left T.t_pos.le h.mass_hi).trans (t_le_sqrt T)
  have h5 : |P.σ * Anderson3D.signVal b - (st.curSt.site z).a| ≤
      (if b = st.savedSign z then 0 else 2 * H.lam) + (C1 + 1) * Real.sqrt T.t := by
    have h1' := abs_le.mp h1; have h2' := abs_le.mp h2; have h3' := abs_le.mp h3
    rw [abs_le]; constructor <;> linarith
  rw [hdiag, show ((P.σ * Anderson3D.signVal b : ℝ) : ℂ) - (((st.curSt.site z).a : ℂ) -
      ((st.portMass z * T.t : ℝ) : ℂ) * (st.curSt.site z).rExact) =
      ((P.σ * Anderson3D.signVal b - (st.curSt.site z).a : ℝ) : ℂ) +
        ((st.portMass z * T.t : ℝ) : ℂ) * (st.curSt.site z).rExact by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]; linarith

/-- The sites queried by a cascade from a slot lie in `K_0`. -/
lemma casc_sub_K0 (st : TileExecState P H T) {x : Torus3D H.L} (hx : x ∈ T.slotList)
    (fin : Torus3D H.L → Bool) : (casc st x fin).queried ⊆ T.K_0 := by
  intro z hz
  have hd := (bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) _ _ _ x).2.1 z hz
  exact (T.hU_cascade_closed x (List.mem_toFinset.mpr hx) z hd).2

/-- A site queried by a cascade from a coupled root is not a pending auxiliary site. -/
lemma casc_not_pending (st : TileExecState P H T) {x : Torus3D H.L}
    (hx : (st.curSt.site x).kind = .coupled) (fin : Torus3D H.L → Bool) {z : Torus3D H.L}
    (hz : z ∈ (casc st x fin).queried) (hk : (st.curSt.site z).kind = .auxiliary) :
    (st.curSt.site z).pending = false := by
  rcases (bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) _ _ _ x).1 z hz with h | h
  · rw [h, hx] at hk; cases hk
  · have hp := (Finset.mem_sdiff.mp h).2
    cases hpp : (st.curSt.site z).pending with
    | false => rfl
    | true => exact absurd (by simp [GlobalStageState.pendingSet, hk, hpp]) hp

/-- **Total diagonal change of a completed cascade.** At most `B_cap` sites reverse. -/
theorem casc_shift_sum_le {cr cA C1 : ℝ} {st : TileExecState P H T} (hC1 : 0 ≤ C1)
    (hok : ∀ v, (st.curSt.site v).kind ≠ .terminal →
      SiteOK P H s cr P.C_r cA P.C_A C1 (st.savedSign v) (st.curSt.site v) (st.portMass v))
    {x : Torus3D H.L} (hx : (st.curSt.site x).kind = .coupled) (fin : Torus3D H.L → Bool)
    (hab : (casc st x fin).aborted = false) :
    ∑ z : {z // z ∈ (casc st x fin).queried},
      ‖((P.σ * Anderson3D.signVal (fin z.1) : ℝ) : ℂ) - tilePhysDiag T st z.1‖ ≤
    (T.B_cap : ℝ) * (2 * H.lam) + (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) *
      ((C1 + 1 + P.C_r) * Real.sqrt T.t) := by
  have hinv := bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega)
    (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign fin x
  have hroot := bfsCascade_root_and_unmarked T.B_cap T.R0
    (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign fin x
  have hact := casc_sub_active st x fin (mem_active_of_ne (by rw [hx]; decide))
  set Z := (casc st x fin).queried with hZ
  set M := (casc st x fin).marked with hM
  have hMZ : M ⊆ Z := hinv.2.2.1
  have hMc : M.card ≤ T.B_cap := (hinv.2.2.2.1 hab).1
  have hZc : Z.card ≤ (2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 := hinv.2.2.2.2
  have hlam := lam_nonneg H
  have hK : 0 ≤ (C1 + 1 + P.C_r) * Real.sqrt T.t :=
    mul_nonneg (by linarith [C_r_pos P]) (Real.sqrt_nonneg _)
  have hterm : ∀ z ∈ Z, ‖((P.σ * Anderson3D.signVal (fin z) : ℝ) : ℂ) - tilePhysDiag T st z‖ ≤
      (if z ∈ M then 2 * H.lam else 0) + (C1 + 1 + P.C_r) * Real.sqrt T.t := by
    intro z hz
    have hnt : (st.curSt.site z).kind ≠ .terminal := (Finset.mem_filter.mp (hact hz)).2
    refine (install_shift_le (hok z hnt) hC1 hnt (casc_not_pending st hx fin hz) (fin z)).trans ?_
    refine add_le_add ?_ le_rfl
    by_cases hzM : z ∈ M
    · rw [ite_eq_left hzM]; split_ifs <;> linarith
    · rw [ite_eq_left (hroot.2.2 z hz hzM), ite_eq_right hzM]
  rw [Finset.univ_eq_attach, Finset.sum_attach Z
    (fun z => ‖((P.σ * Anderson3D.signVal (fin z) : ℝ) : ℂ) - tilePhysDiag T st z‖)]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hMZ]
  refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hMc) (by linarith))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hZc) hK)

/-- **Readiness of an unstopped state.** -/
theorem stepReady_of {η C0 A_pass : ℝ} {σ₀ : Torus3D H.L → Bool} {ω : TileOmega P H T}
    {pre : Torus3D H.L → SiteData} {m0 : Torus3D H.L → ℝ} {st : TileExecState P H T}
    (hA : 1 ≤ A_pass) (hC0 : 0 ≤ C0) (hcs : CoordSmall P H η) (hts : TileSmall T A_pass C0)
    (hent : EntryCoord T η C0 σ₀ pre m0)
    (hslot : ∀ v ∈ T.slotList, (pre v).kind = .coupled → T.allAux = false ∧ (pre v).pending = false)
    (hI : StInv T σ₀ ω pre m0 st) (hc : MatCore st) (hpas : Passive A_pass pre st) :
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
  have hpn : ∀ v ∈ st.curSt.activeSet, (pre v).kind ≠ .terminal := fun v hv =>
    (hI.1.site v).pre_nonterm (Finset.mem_filter.mp hv).2
  have hGx : ∀ x ∈ st.remSlots, (st.curSt.site x).kind ≠ .terminal → ‖st.fullG x x‖ ≤ 2 * A_pass :=
    fun x hx hk => (hpas x (hK0 x hx) (hpn x (mem_active_of_ne hk)) x (hK0 x hx)
      (hpn x (mem_active_of_ne hk))).1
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
      exact mul_le_mul ho.A_hi (hGx x hx hnt) (norm_nonneg _) hCA.le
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
      exact (hpas a (hsub ha) (hpn a (hact ha)) b (hsub hb) (hpn b (hact hb))).1
    · have := casc_shift_sum_le hC1 hok hk fin hab
      exact (mul_le_mul_of_nonneg_left this (by linarith)).trans hts.casc

/-- After a numerical step the stop rule gives the passive bounds; a skip changes nothing. -/
theorem passive_step {A_pass : ℝ} {pre : Torus3D H.L → SiteData} {st st' : TileExecState P H T} (hsh : StepShape A_pass st st')
    (hstop : st'.stopped = false) (h : Passive A_pass pre st) :
    Passive A_pass pre st' := by
  have hrec : ∀ (preN : TileExecState P H T) V far,
      (advanceTileRecords T A_pass st preN V far).stopped = false →
      Passive A_pass pre (advanceTileRecords T A_pass st preN V far) := by
    intro preN V far hs i hi _ j hj _
    unfold advanceTileRecords checkStopThresholds at hs
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hs
    have h8 := hs.2
    push Not at h8
    have h9 := h8 i hi j hj
    exact ⟨h9.1.le, fun ha => (h9.2 ha).le⟩
  cases hsh with
  | skip i sl rc hsl hact h' => subst h'; exact h
  | aux x ξ rc hx hk ha h' => subst h'; exact hrec _ _ _ hstop
  | cpl x f rc hx hk ha h' => subst h'; exact hrec _ _ _ hstop
  | casc x fin rc far hx hk ha hlate hab h' => subst h'; exact hrec _ _ _ hstop

/-- The structural facts of an unstopped prefix. -/
structure PreFacts (T : TileConfig P H s l) (A_pass : ℝ) (σ₀ : Torus3D H.L → Bool)
    (ω : TileOmega P H T) (pre : Torus3D H.L → SiteData) (m0 : Torus3D H.L → ℝ)
    (st : TileExecState P H T) : Prop where
  sites : StInv T σ₀ ω pre m0 st
  mat : MatCore st
  passive : Passive A_pass pre st
  noAlarm : st.spatialAlarm = false

/-- **One unstopped step preserves the structural facts.** -/
theorem preFacts_step {η C0 A_pass : ℝ} {σ₀ : Torus3D H.L → Bool} {ω : TileOmega P H T}
    {pre : Torus3D H.L → SiteData} {m0 : Torus3D H.L → ℝ} {st : TileExecState P H T}
    (hA : 1 ≤ A_pass) (hC0 : 0 ≤ C0) (hcs : CoordSmall P H η) (hts : TileSmall T A_pass C0)
    (hent : EntryCoord T η C0 σ₀ pre m0)
    (hslot : ∀ v ∈ T.slotList, (pre v).kind = .coupled → T.allAux = false ∧ (pre v).pending = false)
    (h : PreFacts T A_pass σ₀ ω pre m0 st) (hk : st.stepIdx < T.numSlots)
    (hstop' : (stepTileExec T A_pass ω st).stopped = false) :
    PreFacts T A_pass σ₀ ω pre m0 (stepTileExec T A_pass ω st) := by
  have hstop := stepTileExec_stopped_false_of_succ T A_pass ω st hstop'
  have hal : (stepTileExec T A_pass ω st).spatialAlarm = false := by
    cases ha : (stepTileExec T A_pass ω st).spatialAlarm with
    | false => rfl
    | true =>
      have := alarm_stopped_step T A_pass ω st (fun h' => by rw [h.noAlarm] at h'; cases h') ha
      rw [hstop'] at this; cases this
  have hsh := stepShape_of_unstopped A_pass ω st h.sites.1.rem_nd hstop'
  exact ⟨stInv_step T σ₀ ω pre m0 A_pass hslot st h.sites hk hstop hal,
    matCore_step hsh h.mat (stepReady_of hA hC0 hcs hts hent hslot h.sites h.mat h.passive),
    passive_step hsh hstop' h.passive, hal⟩

lemma runTilePrefixM_stepIdx (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T) (k : ℕ) :
    (runTilePrefixM T st0 mass0 σ₀ A_pass k ω).stepIdx = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (stepTileExec T A_pass ω (runTilePrefixM T st0 mass0 σ₀ A_pass k ω)).stepIdx = k + 1
    rw [stepTileExec_stepIdx, ih]

/-- **Structural facts at every unstopped prefix of the mass-aware trial.** -/
theorem struct_prefix {η C0 A_pass : ℝ} (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (ω : TileOmega P H T)
    (hA : 1 ≤ A_pass) (hC0 : 0 ≤ C0) (hcs : CoordSmall P H η) (hts : TileSmall T A_pass C0)
    (hent : EntryCoord T η C0 σ₀ (preSiteM T st0 mass0) (preMass st0 mass0))
    (hmat : MatCore (initTileExecStateM T st0 mass0 σ₀))
    (hpas : Passive A_pass (preSiteM T st0 mass0) (initTileExecStateM T st0 mass0 σ₀)) (k : ℕ) (hk : k ≤ T.numSlots)
    (hstop : (runTilePrefixM T st0 mass0 σ₀ A_pass k ω).stopped = false) :
    PreFacts T A_pass σ₀ ω (preSiteM T st0 mass0) (preMass st0 mass0)
      (runTilePrefixM T st0 mass0 σ₀ A_pass k ω) := by
  induction k with
  | zero =>
    exact ⟨runTileFreeM_inv T st0 mass0 σ₀ A_pass ω 0 (Nat.zero_le _) rfl, hmat, hpas, rfl⟩
  | succ k ih =>
    have hs := stepTileExec_stopped_false_of_succ T A_pass ω
      (runTilePrefixM T st0 mass0 σ₀ A_pass k ω) hstop
    exact preFacts_step hA hC0 hcs hts hent (fun v hv h => preSiteM_slot v hv h)
      (ih (by omega) hs) (lt_of_eq_of_lt (runTilePrefixM_stepIdx T st0 mass0 σ₀ A_pass ω k) hk) hstop

end

end Anderson3D.OrdinaryTile.GapAPre
