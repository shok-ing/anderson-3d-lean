import Anderson3D.GapCRowNear
import Anderson3D.GapCGeoCommit

/-!
# Part C, rows after a commit, part 3: the change of every surviving row is one local heat change

* `RowSmall P t` : smallness of the clock used here; it depends on `P` and `t` only.
* `GroupHeat` : what the local heat run of one successful core provides: the bounds
  `HeatClearingSuccessBounds` for `ΔG`, `DG`, and that `ΔG + DG` is, between surviving sites of the
  cut box, the change of the box inverse from the stored diagonal before the commit to the stored
  diagonal after it. Nothing is assumed about the lattice inverse.
* `row_change_local` : for every surviving row `i` of the lattice, `G' - G` on that row is either
  exponentially small, or equals the local change of the unique core near `i` up to an exponentially
  small error. There is no sum over the groups and no volume factor.
-/

namespace Anderson3D.GapCRow

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.ResetGeom Anderson3D.StageTrans Anderson3D.HeatExec
open AndersonTools

noncomputable section

/-- Damping scale of the stored diagonal. -/
def cDamp (P : ScaleParams) (t : ℝ) : ℝ := t * (P.c_r / 2)

/-- Pointwise size of the errors of the box-to-lattice comparison. -/
def tauErr (P : ScaleParams) (t : ℝ) : ℝ :=
  2 * cutErr (6 / cDamp P t) (t ^ 2) (t ^ (5001 : ℕ)) (1 / 2 * t ^ (-4 : ℝ))

/-- Smallness of the clock used by the comparison. -/
structure RowSmall (P : ScaleParams) (t : ℝ) : Prop where
  entry : HeatEntryClockOK P t
  rate : t ^ 2 ≤ cDamp P t / 48
  met : 2 * t ^ 2 * (P.C_met * t ^ (-(103 / 100 : ℝ))) ≤ 1
  err : tauErr P t * (1 + Zsum (t ^ 2 / 4)) ≤ t ^ (10 : ℕ)

section Commit

variable {L : ℕ} [NeZero L] (st : GlobalStageState L) (σ : ℝ) (η : Torus3D L → Bool)
  (V F : Finset (Torus3D L))

lemma commit_site_kind {x : Torus3D L} (hx : x ∉ V) :
    ((applySimultaneousCommit st σ η V F).site x).kind = (st.site x).kind ∧
    ((applySimultaneousCommit st σ η V F).site x).a = (st.site x).a ∧
    ((applySimultaneousCommit st σ η V F).site x).rExact = (st.site x).rExact ∧
    ((applySimultaneousCommit st σ η V F).site x).rStored = (st.site x).rStored := by
  dsimp only [applySimultaneousCommit]
  rw [ite_eq_right hx]
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

lemma commit_physDiag {x : Torus3D L} (hx : x ∉ V) :
    (applySimultaneousCommit st σ η V F).physDiag x = st.physDiag x := by
  obtain ⟨h1, h2, h3, -⟩ := commit_site_kind st σ η V F hx
  unfold GlobalStageState.physDiag; rw [h1, h2, h3]; rfl

lemma commit_storedDiag {x : Torus3D L} (hx : x ∉ V) :
    (applySimultaneousCommit st σ η V F).storedDiag x = st.storedDiag x := by
  obtain ⟨h1, h2, -, h4⟩ := commit_site_kind st σ η V F hx
  unfold GlobalStageState.storedDiag; rw [h1, h2, h4]; rfl

lemma phys_eq_stored_term {x : Torus3D L} (hx : x ∉ st.activeSet) :
    st.physDiag x = st.storedDiag x := by
  have hk : (st.site x).kind = .terminal := by
    by_contra h; exact hx (by simp [GlobalStageState.activeSet, h])
  simp [GlobalStageState.physDiag, GlobalStageState.storedDiag, hk]

lemma phys_sub_stored (ht : 0 ≤ st.t) {x : Torus3D L} (hx : x ∈ st.activeSet) :
    ‖st.physDiag x - st.storedDiag x‖ = st.t * ‖(st.site x).rStored - (st.site x).rExact‖ := by
  have hk : (st.site x).kind ≠ .terminal := (Finset.mem_filter.1 hx).2
  have h1 : st.physDiag x - st.storedDiag x =
      (st.t : ℂ) * ((st.site x).rStored - (st.site x).rExact) := by
    unfold GlobalStageState.physDiag GlobalStageState.storedDiag
    cases h : (st.site x).kind
    · ring
    · ring
    · exact absurd h hk
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]

lemma stored_im {x : Torus3D L} (hx : x ∈ st.activeSet) :
    -(st.storedDiag x).im = st.t * (st.site x).rStored.im := by
  have hk : (st.site x).kind ≠ .terminal := (Finset.mem_filter.1 hx).2
  unfold GlobalStageState.storedDiag
  cases h : (st.site x).kind
  · simp
  · simp
  · exact absurd h hk

end Commit

/-- **Local heat facts of one successful core** `B` with exterior heats `T`, for the states `st`
before and `st'` after the commit. -/
structure GroupHeat {L : ℕ} [NeZero L] (st st' : GlobalStageState L) (B T : Finset (Torus3D L))
    (C_out : ℝ) (inp : HeatBoxInput L) (ΔG DG : Matrix (Torus3D L) (Torus3D L) ℂ) : Prop where
  t_eq : inp.t = st.t
  B_eq : inp.B = B
  A0_eq : inp.A0 = clearingCutBox L st.terminalSet B (clearingRInner st.t) ∩ st.activeSet
  change : ∀ i ∈ inp.A0 \ (inp.B ∪ T), ∀ j ∈ inp.A0 \ (inp.B ∪ T), ΔG i j + DG i j =
    cutExt (clearingCutBox L st.terminalSet B (clearingRInner st.t)) st'.storedDiag st.E i j -
      cutExt (clearingCutBox L st.terminalSet B (clearingRInner st.t)) st.storedDiag st.E i j
  success : HeatClearingSuccessBounds L inp T ΔG DG C_out

section Main

variable {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}
  {st : GlobalStageState H.L} {V F : Finset (Torus3D H.L)} {leaf : Torus3D H.L → Prop}

lemma rpow_four_facts {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) :
    256 ≤ t ^ (-4 : ℝ) ∧ t ^ (-(8 : ℝ)) = t ^ (-4 : ℝ) * t ^ (-4 : ℝ) := by
  constructor
  · have h1 : t ^ (-4 : ℝ) = (t ^ (4 : ℕ))⁻¹ := by
      rw [Real.rpow_neg ht.le]; congr 1; exact_mod_cast Real.rpow_natCast t 4
    rw [h1, le_inv_comm₀ (by norm_num) (by positivity)]
    calc t ^ 4 ≤ (1 / 4) ^ 4 := pow_le_pow_left₀ ht.le ht4 4
      _ = _ := by norm_num
  · rw [← Real.rpow_add ht]; norm_num

/-- Two cores within `40 t^-4` of each other coincide. -/
lemma core_unique (Q : GapC.ClearingRule st V F leaf) (ht : 0 < st.t) (ht4 : st.t ≤ 1 / 4)
    {B B' : Finset (Torus3D H.L)} (hB : B ∈ Q.Succ) (hB' : B' ∈ Q.Succ) {b b' : Torus3D H.L}
    (hb : b ∈ B) (hb' : b' ∈ B') (hd : dR b b' ≤ 40 * st.t ^ (-4 : ℝ)) : B = B' := by
  by_contra hne
  have h1 := Q.group_sep ht ht4 hB hB' hne (Finset.mem_union_left _ hb) (Finset.mem_union_left _ hb')
  obtain ⟨h2, h3⟩ := rpow_four_facts ht ht4
  rw [h3] at h1
  unfold dR at hd
  nlinarith

/-- An installed site within `30 t^-4` of a core belongs to its group. -/
lemma installed_group (Q : GapC.ClearingRule st V F leaf) (ht : 0 < st.t) (ht4 : st.t ≤ 1 / 4)
    {B : Finset (Torus3D H.L)} (hB : B ∈ Q.Succ) {b v : Torus3D H.L} (hb : b ∈ B) (hv : v ∈ V)
    (hd : dR v b ≤ 30 * st.t ^ (-4 : ℝ)) : v ∈ B ∪ Q.T_ext B := by
  obtain ⟨B', hB', hvB'⟩ := (Q.install v).1 hv
  have hv' : v ∈ B' ∪ Q.T_ext B' := Finset.mem_union.2 hvB'
  obtain ⟨b', hb', hd'⟩ := Q.group_near ht hB' hv'
  have hX := (rpow_four_facts ht ht4).1
  have h1 : dR b b' ≤ 40 * st.t ^ (-4 : ℝ) := by
    have h2 := dR_triangle b v b'
    rw [dR_comm b v] at h2
    have h3 : dR v b' ≤ st.t ^ (-4 : ℝ) := hd'
    linarith
  rw [core_unique Q ht ht4 hB hB' hb hb' h1]; exact hv'

/-- The rows close to a core. -/
def NearCore (st : GlobalStageState H.L) (B : Finset (Torus3D H.L)) (i : Torus3D H.L) : Prop :=
  ∃ b ∈ B, dR i b ≤ 3 * st.t ^ (-4 : ℝ)

/-- **Every surviving row changes by at most one local heat change**.
-/
theorem row_change_local (hleg : LegalStageBoundary P H η st) (hS : RowSmall P st.t)
    (hL : 4 * (Nat.ceil (2 * (P.C_met * st.t ^ (-(103 / 100 : ℝ)))) + 2) + 2 < H.L)
    (Q : GapC.ClearingRule st V F leaf)
    (hmet' : ∀ x y : Torus3D H.L,
      (torusL1Dist H.L x y : ℝ) / 2 - P.C_met * st.t ^ (-(103 / 100 : ℝ)) ≤
        collapsedDist H.L (applySimultaneousCommit st P.σ η V F).terminalSet x y)
    {C_out : ℝ} (inp : Finset (Torus3D H.L) → HeatBoxInput H.L)
    (ΔG DG : Finset (Torus3D H.L) → Matrix (Torus3D H.L) (Torus3D H.L) ℂ)
    (hheat : ∀ B ∈ Q.Succ, GroupHeat st (applySimultaneousCommit st P.σ η V F) B (Q.T_ext B) C_out
      (inp B) (ΔG B) (DG B))
    {i : Torus3D H.L} (hi : i ∈ (applySimultaneousCommit st P.σ η V F).activeSet) :
    ((¬ ∃ B ∈ Q.Succ, NearCore st B i) ∧
      ∀ j ∈ (applySimultaneousCommit st P.σ η V F).activeSet,
        ‖(applySimultaneousCommit st P.σ η V F).fullRes i j - st.fullRes i j‖ ≤
          tauErr P st.t * Real.exp (-(st.t ^ 2 / 4 * dR i j))) ∨
    ∃ B ∈ Q.Succ, NearCore st B i ∧ i ∈ (inp B).A0 \ ((inp B).B ∪ Q.T_ext B) ∧
      (inp B).A0 \ ((inp B).B ∪ Q.T_ext B) ⊆ (applySimultaneousCommit st P.σ η V F).activeSet ∧
      ∀ j ∈ (applySimultaneousCommit st P.σ η V F).activeSet,
        ‖(applySimultaneousCommit st P.σ η V F).fullRes i j - st.fullRes i j -
            (if j ∈ (inp B).A0 \ ((inp B).B ∪ Q.T_ext B) then ΔG B i j + DG B i j else 0)‖ ≤
          tauErr P st.t * Real.exp (-(st.t ^ 2 / 4 * dR i j)) := by
  classical
  set st' := applySimultaneousCommit st P.σ η V F with hst'
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have ht : 0 < st.t := hleg.t_eq ▸ H.clock_pos st.stage
  obtain ⟨ht4, hprec, h12, hmet4, hpad, hpadc, -⟩ := hS.entry
  have hcr := P.hcr_pos
  set X : ℝ := st.t ^ (-4 : ℝ) with hX
  have hX256 : 256 ≤ X := (rpow_four_facts ht ht4).1
  have hc : 0 < cDamp P st.t := by unfold cDamp; positivity
  have hν : 0 < st.t ^ 2 := by positivity
  have hν1 : st.t ^ 2 ≤ 1 := by nlinarith
  have hact : st'.activeSet = st.activeSet \ V := applySimultaneousCommit_activeSet st P.σ η V F
  have hsub : st'.activeSet ⊆ st.activeSet := by rw [hact]; exact Finset.sdiff_subset
  have hVA : ∀ x, x ∈ st'.activeSet → x ∉ V := fun x hx => by
    rw [hact] at hx; exact (Finset.mem_sdiff.1 hx).2
  have htermsub : st.terminalSet ⊆ st'.terminalSet := by
    rw [st.terminalSet_eq_compl_activeSet, st'.terminalSet_eq_compl_activeSet]
    exact Finset.compl_subset_compl.2 hsub
  have hmet : ∀ x y : Torus3D H.L,
      (torusL1Dist H.L x y : ℝ) / 2 - P.C_met * st.t ^ (-(103 / 100 : ℝ)) ≤
        collapsedDist H.L st.terminalSet x y := fun x y =>
    (hmet' x y).trans (collapsedDist_mono_subset hL3 htermsub x y)
  -- damping before and after
  have hd1 : ∀ x ∈ st.activeSet, cDamp P st.t ≤ st.t * (st.site x).rExact.im := fun x hx =>
    mul_le_mul_of_nonneg_left (by linarith [(hleg.r_bounds x hx).1]) ht.le
  have hs1 : ∀ x ∈ st.activeSet, cDamp P st.t ≤ -(st.storedDiag x).im := fun x hx => by
    rw [stored_im st hx]
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    have h1 := (abs_le.1 ((Complex.abs_im_le_norm _).trans (hleg.stored_prec x hx))).1
    rw [Complex.sub_im] at h1
    linarith [(hleg.r_bounds x hx).1]
  have hd2 : ∀ x ∈ st'.activeSet, cDamp P st.t ≤ st'.t * (st'.site x).rExact.im := fun x hx => by
    rw [(commit_site_kind st P.σ η V F (hVA x hx)).2.2.1]; exact hd1 x (hsub hx)
  have hs2 : ∀ x ∈ st'.activeSet, cDamp P st.t ≤ -(st'.storedDiag x).im := fun x hx => by
    rw [commit_storedDiag st P.σ η V F (hVA x hx)]; exact hs1 x (hsub hx)
  have hp1 : ∀ x ∈ st.activeSet, ‖st.physDiag x - st.storedDiag x‖ ≤ st.t ^ (5001 : ℕ) :=
    fun x hx => by
      rw [phys_sub_stored st ht.le hx, pow_succ' st.t 5000]
      exact mul_le_mul_of_nonneg_left (hleg.stored_prec x hx) ht.le
  have hp2 : ∀ x ∈ st'.activeSet, ‖st'.physDiag x - st'.storedDiag x‖ ≤ st.t ^ (5001 : ℕ) :=
    fun x hx => by
      rw [commit_physDiag st P.σ η V F (hVA x hx), commit_storedDiag st P.σ η V F (hVA x hx)]
      exact hp1 x (hsub hx)
  have hε : (0 : ℝ) ≤ st.t ^ (5001 : ℕ) := by positivity
  have hnotT : ∀ x, x ∉ st.terminalSet → x ∈ st.activeSet := fun x hx => by
    rw [st.terminalSet_eq_compl_activeSet, Finset.mem_compl, not_not] at hx; exact hx
  have hnotT' : ∀ x, x ∉ st'.terminalSet → x ∈ st'.activeSet := fun x hx => by
    rw [st'.terminalSet_eq_compl_activeSet, Finset.mem_compl, not_not] at hx; exact hx
  by_cases hnear : ∃ B ∈ Q.Succ, NearCore st B i
  · -- rows near a core
    right
    obtain ⟨B, hB, hnb⟩ := hnear
    obtain ⟨b, hb, hib⟩ := hnb
    have hh := hheat B hB
    set Qb := clearingCutBox H.L st.terminalSet B (clearingRInner st.t) with hQb
    have hRin : 8 * X ≤ (clearingRInner st.t : ℝ) := Nat.le_ceil _
    -- the inner ball lies in the box
    have hball : ∀ x : Torus3D H.L, ∀ b' ∈ B, dR x b' ≤ 8 * X → x ∈ Qb := fun x b' hb' hd =>
      l1Nbhd_subset_clearingCutBox st.terminalSet B _ (Finset.mem_filter.2
        ⟨Finset.mem_univ x, b', hb', by
          have h1 : (torusL1Dist H.L x b' : ℝ) ≤ (clearingRInner st.t : ℝ) := hd.trans hRin
          exact_mod_cast h1⟩)
    have hpadQ : ∀ x ∈ Qb, ∃ b' ∈ B, dR x b' ≤ 10 * X := fun x hx => by
      obtain ⟨b', hb', hd⟩ := clearingCutBox_pad_radius st.terminalSet B (clearingRInner st.t) hmet x hx
      refine ⟨b', hb', le_trans ?_ hpad⟩
      unfold dR; exact_mod_cast hd
    have hgrp : ∀ v ∈ V, v ∈ Qb → v ∈ B ∪ Q.T_ext B := fun v hv hvQ => by
      obtain ⟨b', hb', hd⟩ := hpadQ v hvQ
      exact installed_group Q ht ht4 hB hb' hv (by linarith)
    have hiA : i ∈ st.activeSet := hsub hi
    have hiQ : i ∈ Qb := hball i b hb (by linarith)
    have hBsub : B ∪ Q.T_ext B ⊆ V := fun v hv => (Q.install v).2 ⟨B, hB, Finset.mem_union.1 hv⟩
    have hRloc : ∀ x, x ∈ (inp B).A0 \ ((inp B).B ∪ Q.T_ext B) ↔ x ∈ Qb ∧ x ∈ st'.activeSet := by
      intro x
      rw [hh.A0_eq, hh.B_eq, hact, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun hv => h3 (hgrp x hv h1)⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun hv => h3 (hBsub hv)⟩
    -- boundary edges
    have hcut1 : ∀ x ∈ Qb, ∀ w ∉ Qb, torusAdj H.L x w → x ∈ st.activeSet ∧ w ∈ st.activeSet :=
      fun x hx w hw hadj => by
        obtain ⟨h1, h2⟩ := (clearingCutBox_no_cut_term hL3 st.terminalSet B _).2 x hx w hw hadj
        exact ⟨hnotT x h1, hnotT w h2⟩
    have hfarw : ∀ w ∉ Qb, ∀ b' ∈ B, 8 * X < dR w b' := fun w hw b' hb' => by
      by_contra h; exact hw (hball w b' hb' (not_lt.1 h))
    have hgn : ∀ v ∈ B ∪ Q.T_ext B, ∃ b' ∈ B, dR v b' ≤ X := fun v hv => Q.group_near ht hB hv
    have hcut2 : ∀ x ∈ Qb, ∀ w ∉ Qb, torusAdj H.L x w → x ∈ st'.activeSet ∧ w ∈ st'.activeSet :=
      fun x hx w hw hadj => by
        obtain ⟨h1, h2⟩ := hcut1 x hx w hw hadj
        rw [hact]
        refine ⟨Finset.mem_sdiff.2 ⟨h1, fun hv => ?_⟩, Finset.mem_sdiff.2 ⟨h2, fun hv => ?_⟩⟩
        · obtain ⟨b', hb', hd⟩ := hgn x (hgrp x hv hx)
          have h3 := dR_triangle w x b'
          rw [dR_comm w x, dR_adj hadj] at h3
          linarith [hfarw w hw b' hb']
        · obtain ⟨b', hb', hd⟩ := hpadQ x hx
          have h3 := dR_triangle w x b'
          rw [dR_comm w x, dR_adj hadj] at h3
          obtain ⟨b₂, hb₂, hd₂⟩ := hgn w (installed_group Q ht ht4 hB hb' hv (by linarith))
          linarith [hfarw w hw b₂ hb₂]
    have hRb : ∀ x ∈ Qb, ∀ w ∉ Qb, torusAdj H.L x w → 1 / 2 * X ≤ dR i x ∧ 1 / 2 * X ≤ dR i w :=
      fun x hx w hw hadj => by
        have h1 := hfarw w hw b hb
        have h2 := dR_triangle w i b
        have h3 := dR_triangle i x w
        rw [dR_adj hadj] at h3
        rw [dR_comm w i] at h2
        constructor <;> linarith
    have hterm1 : ∀ x ∈ Qb, x ∉ st.activeSet → st.physDiag x = st.storedDiag x :=
      fun x _ hx => phys_eq_stored_term st hx
    have hterm2 : ∀ x ∈ Qb, x ∉ st'.activeSet → st'.physDiag x = st'.storedDiag x :=
      fun x _ hx => phys_eq_stored_term st' hx
    refine ⟨B, hB, ⟨b, hb, hib⟩, (hRloc i).2 ⟨hiQ, hi⟩, fun x hx => ((hRloc x).1 hx).2, fun j hj => ?_⟩
    have k1 := near_compare st Qb st.storedDiag (R := 1 / 2 * X) hL hc h12 hν hν1 hS.rate hS.met hε hd1
      (fun x _ hx => hs1 x hx) hmet hterm1 (fun x _ hx => hp1 x hx) hcut1 hiQ hiA hRb (hsub hj)
    have k2 := near_compare st' Qb st'.storedDiag (R := 1 / 2 * X) hL hc h12 hν hν1 hS.rate hS.met hε
      hd2 (fun x _ hx => hs2 x hx) hmet' hterm2 (fun x _ hx => hp2 x hx) hcut2 hiQ hi hRb hj
    have hEeq : st'.E = st.E := rfl
    rw [hEeq] at k2
    have hval : (if j ∈ (inp B).A0 \ ((inp B).B ∪ Q.T_ext B) then ΔG B i j + DG B i j else 0) =
        cutExt Qb st'.storedDiag st.E i j - cutExt Qb st.storedDiag st.E i j := by
      by_cases hjQ : j ∈ Qb
      · rw [ite_eq_left ((hRloc j).2 ⟨hjQ, hj⟩)]
        exact hh.change i ((hRloc i).2 ⟨hiQ, hi⟩) j ((hRloc j).2 ⟨hjQ, hj⟩)
      · rw [ite_eq_right (fun h => hjQ ((hRloc j).1 h).1)]
        simp [cutExt, hjQ]
    rw [hval]
    calc _ = ‖(cutExt Qb st.storedDiag st.E i j - st.fullRes i j) -
          (cutExt Qb st'.storedDiag st.E i j - st'.fullRes i j)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by unfold tauErr; linarith
  · -- rows far from all cores
    left
    refine ⟨hnear, fun j hj => ?_⟩
    have hfar : ∀ v ∈ V, 2 * X < dR i v := fun v hv => by
      obtain ⟨B, hB, hvB⟩ := (Q.install v).1 hv
      obtain ⟨b, hb, hd⟩ := Q.group_near ht hB (Finset.mem_union.2 hvB)
      have hd' : dR v b ≤ X := hd
      by_contra hle
      refine hnear ⟨B, hB, b, hb, ?_⟩
      linarith [dR_triangle i v b, not_lt.1 hle]
    let W := clearingCutBox H.L st'.terminalSet V 0
    have hVW : V ⊆ W := core_subset_clearingCutBox st'.terminalSet V 0
    have hW : ∀ x ∈ W, ∃ v ∈ V, dR x v ≤ X := fun x hx => by
      obtain ⟨v, hv, hd⟩ := clearingCutBox_pad_radius st'.terminalSet V 0 hmet' x hx
      refine ⟨v, hv, le_trans ?_ hmet4⟩
      have h0 : 0 ≤ 2 * (P.C_met * st.t ^ (-(103 / 100 : ℝ))) := by
        have := P.hCmet_pos; positivity
      have h1 : (torusL1Dist H.L x v : ℝ) ≤
          (Nat.floor (2 * (P.C_met * st.t ^ (-(103 / 100 : ℝ)))) : ℝ) := by
        exact_mod_cast (by simpa using hd)
      exact h1.trans (Nat.floor_le h0)
    have hno := (clearingCutBox_no_cut_term hL3 st'.terminalSet V 0).2
    have hiW : i ∉ W := fun h => by
      obtain ⟨v, hv, hd⟩ := hW i h; linarith [hfar v hv]
    have hcut : ∀ x ∈ Wᶜ, ∀ w ∉ Wᶜ, torusAdj H.L x w → x ∈ st'.activeSet ∧ w ∈ st'.activeSet :=
      fun x hx w hw hadj => by
        have hxW := Finset.mem_compl.1 hx
        have hwW : w ∈ W := by by_contra h; exact hw (Finset.mem_compl.2 h)
        obtain ⟨h1, h2⟩ := hno w hwW x hxW ((torusAdj_comm H.L x w).1 hadj)
        exact ⟨hnotT' x h2, hnotT' w h1⟩
    have hRb : ∀ x ∈ Wᶜ, ∀ w ∉ Wᶜ, torusAdj H.L x w → 1 / 2 * X ≤ dR i x ∧ 1 / 2 * X ≤ dR i w :=
      fun x hx w hw hadj => by
        have hwW : w ∈ W := by by_contra h; exact hw (Finset.mem_compl.2 h)
        obtain ⟨v, hv, hd⟩ := hW w hwW
        have h1 := hfar v hv
        have h2 := dR_triangle i w v
        have h3 := dR_triangle i x w
        rw [dR_adj hadj] at h3
        constructor <;> linarith
    have key := far_compare st st' Wᶜ (R := 1 / 2 * X) hL hc h12 hν hν1 hS.rate hS.met rfl hsub hd1
      hd2 hmet' (fun x hx => commit_physDiag st P.σ η V F fun hv => Finset.mem_compl.1 hx (hVW hv))
      hcut (Finset.mem_compl.2 hiW) hi hRb hj
    refine key.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    unfold tauErr cutErr
    have hZ := (Zsum_pos (show 0 < st.t ^ 2 / 4 by positivity)).le
    have h1 : (0 : ℝ) + 12 * Real.exp (-(st.t ^ 2 / 2 * (1 / 2 * X))) ≤
        st.t ^ (5001 : ℕ) + 12 * Real.exp (-(st.t ^ 2 / 2 * (1 / 2 * X))) := by linarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by positivity)) hZ) (by norm_num)

end Main

end

end Anderson3D.GapCRow
