import Anderson3D.GapAPreMain
import Anderson3D.GapCGeoOrd
import Anderson3D.GapCLegalNextCore

/-!
# Joining the installation history to the metric inputs

* `commit_metric_of_rule`: the collapsed metric of the state right after a commit, in the form that
  `GapAReset2.second_reset_inputs_of_lag` takes, from the after-sweep cover and `GapC.ClearingRule`;
* `metricOK_entry`, `metricOK_prefix`: `GapAPre.MetricOK` for the state before a tile and for every
  prefix without spatial alarm of the trial of ANY configuration on the slots of that tile, with
  `B = 2 C_met t_s^(-103/100)`;
* `metricOK_prefix_allAux`: the all-auxiliary retry, which installs nothing.

The terminals of a prefix are rooted in the tiles processed so far and the current one, so they are
ordinary groups of the same stage and no further family is needed.
-/

namespace Anderson3D.GapAJoin

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open Anderson3D.GapC Anderson3D.GapC.Geo Anderson3D.GapCLegal Anderson3D.OrdinaryTile.GapAPre
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. After the commit -/

/-- **The metric bound of the committed state**, from the cover after the sweep and the installation
rule. -/
theorem commit_metric_of_rule {C_ord c_o : ℝ} (hNum : InstallNumerics P H (stdScales H C_ord c_o))
    (h4 : H.clock 0 ≤ 1 / 4) {s : ℕ} (hs : s + 1 ≤ H.J_clear) {η : Torus3D H.L → Bool}
    {st : GlobalStageState H.L} (ht : st.t = H.clock (s + 1))
    (hmid : InstallCover H.L (stdScales H C_ord c_o) (midIndex H (s + 1)) st.terminalSet)
    {V F : Finset (Torus3D H.L)} {leaf : Torus3D H.L → Prop} (Q : GapC.ClearingRule st V F leaf) :
    ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 -
      P.C_met * st.t ^ (-(103 / 100 : ℝ)) ≤
        ResetGeom.collapsedDist H.L (cst P.σ η st V F).terminalSet x y := by
  have hcov : InstallCover H.L (stdScales H C_ord c_o) (outIndex H (s + 1))
      (cst P.σ η st V F).terminalSet := by
    rw [StageTrans.applySimultaneousCommit_terminalSet]
    exact commit_cover hs hmid (clrInstall_std Q ht h4)
  intro x y
  rw [ht]
  exact cover_metric hNum (hs.trans H.hJ_le) hcov x y

/-- The same from the after-sweep predicate of the two-level run. -/
theorem commit_metric_of_bufMid {C_ord c_o : ℝ}
    (hNum : InstallNumerics P H (stdScales H C_ord c_o)) (h4 : H.clock 0 ≤ 1 / 4) {s : ℕ}
    (hs : s + 1 ≤ H.J_clear) {η : Torus3D H.L → Bool} {BfMid : GapALegal.StageBuffers P H}
    {st : GlobalStageState H.L} (hb : BufLegalMMid P H BfMid (stdScales H C_ord c_o) (s + 1) η st)
    {V F : Finset (Torus3D H.L)} {leaf : Torus3D H.L → Prop} (Q : GapC.ClearingRule st V F leaf) :
    ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 -
      P.C_met * st.t ^ (-(103 / 100 : ℝ)) ≤
        ResetGeom.collapsedDist H.L (cst P.σ η st V F).terminalSet x y :=
  commit_metric_of_rule hNum h4 hs (by rw [hb.buf.legal.t_eq, hb.buf.stage_eq]) hb.met Q

/-! ## 2. Prefixes of one trial -/

section Tile

variable {s l : ℕ}

theorem tileMarkInv_prefixM (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ)
    (ω : TileOmega P H T) :
    TileMarkInv T ω st0.site (runTilePrefixM T st0 mass0 σ₀ A_pass k ω) :=
  tileMarkInv_iter T A_pass ω st0.site _ (tileMarkInv_fresh T ω _ _ rfl rfl fun v h =>
    (preconvertStateM_kind_terminal T.t st0 mass0 (T.preconvSet st0) v).mp h) k

/-- A prefix of an all-auxiliary trial installs nothing. -/
theorem prefixM_allAux (T : TileConfig P H s l) (hall : T.allAux = true)
    (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) (v : Torus3D H.L)
    (hv : ((runTilePrefixM T st0 mass0 σ₀ A_pass k ω).curSt.site v).kind = .terminal) :
    (st0.site v).kind = .terminal := by
  have hiter : ∀ k, KindPendOK T ω (preconvertStateM T.t st0 mass0 (T.preconvSet st0)).site
      (runTilePrefixM T st0 mass0 σ₀ A_pass k ω).curSt.site := by
    intro k
    induction k with
    | zero => exact KindPendOK.refl _ _ _
    | succ k ih => exact ih.trans (kindPendOK_step T A_pass ω _)
  rcases (hiter k v).2.2 hv with h | h
  · exact (preconvertStateM_kind_terminal T.t st0 mass0 (T.preconvSet st0) v).mp h
  · exact absurd h (not_installWit_of_allAux T hall ω v)

lemma metricOK_of_terminal {T : TileConfig P H s l} {B : ℝ} {st : TileExecState P H T}
    {T' : Finset (Torus3D H.L)} (hsub : st.curSt.terminalSet ⊆ T')
    (h : ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - B ≤
      ResetGeom.collapsedDist H.L T' x y) : MetricOK B st := by
  intro x y
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  refine (h x y).trans (GapC.collapsedDist_antitone hL3 (fun v hv => hsub ?_) x y)
  rw [msOf_act] at hv
  simpa [GlobalStageState.activeSet, GlobalStageState.terminalSet] using hv

end Tile

/-! ## 3. The tiles of a sweep -/

section Sweep

variable {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
  (st0 : GlobalStageState H.L)

/-- Rooted installation with the uniform tile data of the stage and no condition on the roots. -/
def StageRooted (B : ℕ) (T_in T_out : Finset (Torus3D H.L)) : Prop :=
  RootedInstall (fun k => (sch.cfg k).Q_tile) (fun _ => stRalarm H s) (fun _ => B)
    (fun _ => (B + 1) * stR0 H s) (fun _ _ => True) T_in T_out

variable {sch ω d st0}

lemma sparse_uniform {l B : ℕ} {T : TileConfig P H s l} (hcap : T.B_cap ≤ B)
    {Q : Finset (Torus3D H.L)} (hQ : T.Q_tile ⊆ Q) {F : Torus3D H.L → Prop}
    {X : Finset (Torus3D H.L)} (h : SparseRoots T.Q_tile T.Ralarm T.B_cap F X) :
    SparseRoots Q (stRalarm H s) B (fun _ => True) X :=
  ⟨h.1.trans hQ, fun _ _ => trivial, fun c hc => (h.2.2 c hc).trans hcap⟩

/-- The terminals before tile `j` are rooted in the tiles processed so far, and those of a further
step rooted in tile `j` as well. -/
theorem stageRooted_extend {B : ℕ} (hcap : ∀ k, (sch.cfg k).B_cap ≤ B) (hnd : sch.order.Nodup)
    (hd : AlarmSound sch ω d st0) {j : ℕ} (hj : j < sch.order.length)
    {T_out : Finset (Torus3D H.L)}
    (hstep : ∃ X, SparseRoots (sch.cfg sch.order[j]).Q_tile (stRalarm H s) B (fun _ => True) X ∧
      ∀ v ∈ T_out, v ∉ (prefixAccM sch ω d st0 j).st.terminalSet →
        ∃ x ∈ X, ResetGeom.torusLinfDist H.L x v ≤ (B + 1) * stR0 H s) :
    StageRooted sch B st0.terminalSet T_out := by
  classical
  have hlen : (sch.order.take (j + 1)).length = j + 1 := by
    rw [List.length_take]; omega
  have hget : ∀ i (hi : i < (sch.order.take (j + 1)).length),
      (sch.order.take (j + 1))[i] = sch.order[i]'(by omega) := fun i hi => List.getElem_take
  -- fold over pairs: terminal set reached so far, with the last step replaced by `T_out`
  let acc : ℕ → Finset (Torus3D H.L) := fun i =>
    if i ≤ j then (prefixAccM sch ω d st0 i).st.terminalSet else T_out
  let α := ℕ
  have key := rootedInstall_foldl' (fun k => (sch.cfg k).Q_tile) (fun _ => stRalarm H s)
    (fun _ => B) (fun _ => (B + 1) * stR0 H s) (fun _ _ => True)
    (fun (i : ℕ) (_ : Fin sch.nT) => i + 1) acc (sch.order.take (j + 1))
    (hnd.sublist (List.take_sublist _ _)) 0 (fun i hi => ?_)
  · have hfold : ∀ (l : List (Fin sch.nT)) (a : ℕ),
        l.foldl (fun (i : ℕ) (_ : Fin sch.nT) => i + 1) a = a + l.length := by
      intro l
      induction l with
      | nil => intro a; rfl
      | cons b l ih => intro a; rw [List.foldl_cons, ih, List.length_cons]; omega
    rw [hfold, hlen] at key
    have e0 : acc 0 = st0.terminalSet := by
      simp only [acc, Nat.zero_le, ↓reduceIte]; rfl
    have e1 : acc (0 + (j + 1)) = T_out := by
      simp only [acc]; exact ite_eq_right (by omega)
    rw [e0, e1] at key
    exact key
  · have hfold : ∀ (l : List (Fin sch.nT)) (a : ℕ),
        l.foldl (fun (i : ℕ) (_ : Fin sch.nT) => i + 1) a = a + l.length := by
      intro l
      induction l with
      | nil => intro a; rfl
      | cons b l ih => intro a; rw [List.foldl_cons, ih, List.length_cons]; omega
    have hi' : i ≤ j := by omega
    have hlt : ((sch.order.take (j + 1)).take i).length = i := by
      rw [List.length_take, hlen]; omega
    rw [hfold, hlt, hget i hi, Nat.zero_add]
    rcases Nat.lt_or_eq_of_le hi' with h | rfl
    · have a1 : acc i = (prefixAccM sch ω d st0 i).st.terminalSet := ite_eq_left hi'
      have a2 : acc (i + 1) = (prefixAccM sch ω d st0 (i + 1)).st.terminalSet :=
        ite_eq_left (by omega)
      rw [a1, a2, prefixAccM_succ sch ω d st0 i (by omega)]
      obtain ⟨X, hX, hXv⟩ := stepRoots_tileStepM sch ω (prefixAccM sch ω d st0 i)
        (sch.order[i]'(by omega)) (d _) (hd i (by omega))
      refine ⟨X, sparse_uniform (hcap _) subset_rfl hX, fun v hv hv0 => ?_⟩
      obtain ⟨x, hx, hdx⟩ := hXv v hv hv0
      exact ⟨x, hx, hdx.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hcap _)))⟩
    · have a1 : acc i = (prefixAccM sch ω d st0 i).st.terminalSet := ite_eq_left le_rfl
      have a2 : acc (i + 1) = T_out := ite_eq_right (by omega)
      rw [a1, a2]
      exact hstep

/-- **The metric bound for any stage-rooted terminal set**, at the entering clock. -/
theorem stageRooted_metric {B N : ℕ} (hs : s < H.m)
    (hNum : InstallNumerics P H (stdScales H (swCord B N) (swSep P.q)))
    (hover : ∀ x : Torus3D H.L, ∃ A : Finset (Fin sch.nT), A.card ≤ N ∧
      ∀ k, (∃ y ∈ (sch.cfg k).Q_tile, ResetGeom.torusLinfDist H.L x y ≤ stRalarm H s) → k ∈ A)
    (hsmall : H.clock 0 ≤ swClock B N) {T_in T_out : Finset (Torus3D H.L)}
    (hin : InstallCover H.L (stdScales H (swCord B N) (swSep P.q)) (outIndex H s) T_in)
    (h : StageRooted sch B T_in T_out) (x y : Torus3D H.L) :
    (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - 2 * P.C_met * H.clock s ^ (-(103 / 100 : ℝ)) ≤
      ResetGeom.collapsedDist H.L T_out x y := by
  have hO : OrdInstall H.L (stdScales H (swCord B N) (swSep P.q)) (s + 1) T_in T_out :=
    RootedInstall.ordInstall (n := sch.nT) ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl,
      hover⟩ hsmall h
  have hc := (sweep_cover hs hin hO).mono (midIndex_sub_outIndex H (s + 1)) (le_refl _)
  have hm := cover_metric hNum hs hc x y
  have ht := H.clock_pos s
  have hp : 0 < H.clock s ^ (-(103 / 100 : ℝ)) := Real.rpow_pos_of_pos ht _
  have hq : P.q ^ (-(103 / 100 : ℝ)) ≤ 2 := by
    have hq0 := P.hq0
    have h1 : (3 / 4 : ℝ) ^ (103 / 100 : ℝ) ≤ P.q ^ (103 / 100 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) P.hq_lo.le (by norm_num)
    have h2 : (3 / 4 : ℝ) ^ (2 : ℝ) ≤ (3 / 4 : ℝ) ^ (103 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h3 : (1 / 2 : ℝ) ≤ P.q ^ (103 / 100 : ℝ) := by
      refine le_trans ?_ (h2.trans h1)
      rw [Real.rpow_two]; norm_num
    rw [Real.rpow_neg hq0.le]
    exact (inv_anti₀ (by norm_num) h3).trans (by norm_num)
  have hclk : H.clock (s + 1) ^ (-(103 / 100 : ℝ)) ≤ 2 * H.clock s ^ (-(103 / 100 : ℝ)) := by
    rw [H.clock_succ, Real.mul_rpow P.hq0.le ht.le]
    exact mul_le_mul_of_nonneg_right hq hp.le
  have := mul_le_mul_of_nonneg_left hclk P.hCmet_pos.le
  linarith

/-- Fixed data of one sweep for the metric bound at its prefixes. -/
structure MetricSweep (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
    (st0 : GlobalStageState H.L) (B N : ℕ) : Prop where
  hs : s < H.m
  num : InstallNumerics P H (stdScales H (swCord B N) (swSep P.q))
  small : H.clock 0 ≤ swClock B N
  cap : ∀ k, (sch.cfg k).B_cap ≤ B
  overlap : ∀ x : Torus3D H.L, ∃ A : Finset (Fin sch.nT), A.card ≤ N ∧
    ∀ k, (∃ y ∈ (sch.cfg k).Q_tile, ResetGeom.torusLinfDist H.L x y ≤ stRalarm H s) → k ∈ A
  nodup : sch.order.Nodup
  alarm : AlarmSound sch ω d st0
  cover : InstallCover H.L (stdScales H (swCord B N) (swSep P.q)) (outIndex H s) st0.terminalSet

variable {B N : ℕ}

/-- **Accumulator state before tile `j`.** -/
theorem MetricSweep.acc (h : MetricSweep sch ω d st0 B N) {j : ℕ} (hj : j < sch.order.length)
    (x y : Torus3D H.L) :
    (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - 2 * P.C_met * H.clock s ^ (-(103 / 100 : ℝ)) ≤
      ResetGeom.collapsedDist H.L (prefixAccM sch ω d st0 j).st.terminalSet x y :=
  stageRooted_metric h.hs h.num h.overlap h.small h.cover
    (stageRooted_extend h.cap h.nodup h.alarm hj
      ⟨∅, sparseRoots_empty _ _ _ _, fun _ hv hv0 => absurd hv hv0⟩) x y

/-- **`MetricOK` at the entry of a trial** of any configuration `T` from any state `st1` whose
terminals are terminals of the accumulator (for instance the accumulator itself, or its rollback). -/
theorem metricOK_entry (h : MetricSweep sch ω d st0 B N) {j : ℕ} (hj : j < sch.order.length)
    {l : ℕ} (T : TileConfig P H s l) {st1 : GlobalStageState H.L}
    (hsub : st1.terminalSet ⊆ (prefixAccM sch ω d st0 j).st.terminalSet)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) :
    MetricOK (2 * P.C_met * T.t ^ (-(103 / 100 : ℝ))) (initTileExecStateM T st1 mass0 σ₀) :=
  metricOK_of_terminal (fun v hv => hsub (mem_terminalSet'.mpr
    ((preconvertStateM_kind_terminal T.t st1 mass0 (T.preconvSet st1) v).mp
      (mem_terminalSet'.mp hv)))) (h.acc hj)

/-- **`MetricOK` at every prefix without spatial alarm**, for any configuration `T` on the slots of
tile `j`, any entering masses and signs, and every sample. -/
theorem metricOK_prefix (h : MetricSweep sch ω d st0 B N) {j : ℕ} (hj : j < sch.order.length)
    {l : ℕ} (T : TileConfig P H s l) (hQ : T.Q_tile ⊆ (sch.cfg sch.order[j]).Q_tile)
    (hcap : T.B_cap ≤ B) {st1 : GlobalStageState H.L}
    (hsub : st1.terminalSet ⊆ (prefixAccM sch ω d st0 j).st.terminalSet)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ)
    (ωT : TileOmega P H T)
    (hal : (runTilePrefixM T st1 mass0 σ₀ A_pass k ωT).spatialAlarm = false) :
    MetricOK (2 * P.C_met * T.t ^ (-(103 / 100 : ℝ)))
      (runTilePrefixM T st1 mass0 σ₀ A_pass k ωT) := by
  obtain ⟨X, hX, hXv⟩ := (tileMarkInv_prefixM T st1 mass0 σ₀ A_pass k ωT).sparse_roots hal
  refine metricOK_of_terminal subset_rfl (stageRooted_metric h.hs h.num h.overlap h.small h.cover
    (stageRooted_extend h.cap h.nodup h.alarm hj
      ⟨X, sparse_uniform hcap hQ hX, fun v hv hv0 => ?_⟩))
  obtain ⟨x, hx, hdx⟩ := (hXv v (mem_terminalSet'.mp hv)).resolve_left
    fun h' => hv0 (hsub (mem_terminalSet'.mpr h'))
  exact ⟨x, hx, hdx.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hcap))⟩

/-- **`MetricOK` at every prefix of an all-auxiliary trial**, with no condition on the alarm. -/
theorem metricOK_prefix_allAux (h : MetricSweep sch ω d st0 B N) {j : ℕ}
    (hj : j < sch.order.length) {l : ℕ} (T : TileConfig P H s l) (hall : T.allAux = true)
    {st1 : GlobalStageState H.L}
    (hsub : st1.terminalSet ⊆ (prefixAccM sch ω d st0 j).st.terminalSet)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ)
    (ωT : TileOmega P H T) :
    MetricOK (2 * P.C_met * T.t ^ (-(103 / 100 : ℝ)))
      (runTilePrefixM T st1 mass0 σ₀ A_pass k ωT) :=
  metricOK_of_terminal (fun v hv => hsub (mem_terminalSet'.mpr
    (prefixM_allAux T hall st1 mass0 σ₀ A_pass k ωT v (mem_terminalSet'.mp hv)))) (h.acc hj)

/-- The rollback of a rejected tile keeps the terminals. -/
lemma rollbackM_terminalSet (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) :
    (rollbackM sch acc k).terminalSet ⊆ acc.st.terminalSet := fun v hv => by
  have h := mem_terminalSet'.mp hv
  unfold rollbackM at h
  rw [markPending_kind] at h
  exact mem_terminalSet'.mpr h

end Sweep

end

end Anderson3D.GapAJoin
