import Anderson3D.GapTransBlk
import Anderson3D.GapAPreMain
import Anderson3D.GapLocBox
import Anderson3D.GapAJoinMetric
import Anderson3D.GapCGeoMass

/-!
# Transfer stored → exact, 17: the block hypothesis and invertibility along the free run

`metricOK_free`: the metric bound at the prefixes of the free run without spatial alarm. The free run is
the same for every passive set (`runTileFreeM_eqK`); it differs from the stopped run after a numerical
stop, so the bound is taken from the marks of the free run itself.
`unit_run`: the exact operators are invertible there.  `blkHyp_run`: `BlkHyp`.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open Anderson3D.GapALegal Anderson3D.OrdinaryTile.GapAPre
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {X δ A : ℝ}
  {B R : Finset (Torus3D H.L)}

lemma mem_term {st : GlobalStageState H.L} {v : Torus3D H.L} :
    v ∈ st.terminalSet ↔ (st.site v).kind = .terminal := by
  simp [GlobalStageState.terminalSet]

section Metric
open Anderson3D.GapAJoin Anderson3D.GapC
variable {Ω : Type} {sch : SweepSchedule P H Ω s} {ω : Ω} {d : ∀ k, TileDecision sch k}
  {st0 : GlobalStageState H.L} {Bc N : ℕ}

/-- **`MetricOK` at every prefix of the free run without spatial alarm.** -/
theorem metricOK_free (h : MetricSweep sch ω d st0 Bc N) {j : ℕ} (hj : j < sch.order.length)
    {l : ℕ} (T : TileConfig P H s l) (hQ : T.Q_tile ⊆ (sch.cfg sch.order[j]).Q_tile)
    (hcap : T.B_cap ≤ Bc) {st1 : GlobalStageState H.L}
    (hsub : st1.terminalSet ⊆ (prefixAccM sch ω d st0 j).st.terminalSet)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (ωT : TileOmega P H T)
    (hal : (runTileFreeM T st1 mass0 σ₀ A_pass k ωT).spatialAlarm = false) :
    MetricOK (2 * P.C_met * T.t ^ (-(103 / 100 : ℝ))) (runTileFreeM T st1 mass0 σ₀ A_pass k ωT) := by
  obtain ⟨X, hX, hXv⟩ := (Anderson3D.GapC.Geo.tileMarkInv_free T st1 mass0 σ₀ A_pass k ωT).sparse_roots hal
  refine metricOK_of_terminal subset_rfl (stageRooted_metric h.hs h.num h.overlap h.small h.cover
    (stageRooted_extend h.cap h.nodup h.alarm hj
      ⟨X, sparse_uniform hcap hQ hX, fun v hv hv0 => ?_⟩))
  obtain ⟨x, hx, hdx⟩ := (hXv v (mem_term.mp hv)).resolve_left
    fun h' => hv0 (hsub (mem_term.mpr h'))
  exact ⟨x, hx, hdx.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hcap))⟩

end Metric

section Tel
variable {e0 h0 : TileExecState P H T}

/-- The record of the lag is its change at surviving sites. -/
lemma lag_tel (E : Ent T X δ B R e0 h0) (ω : TileOmega P H T) {k : ℕ} (hk : k ≤ T.numSlots)
    (hal : (iterFree T A ω e0 k).spatialAlarm = false) (i : Torus3D H.L)
    (ha : i ∈ (iterFree T A ω e0 k).curSt.activeSet) :
    tileDiagU T (iterFree T A ω e0 k) i = tileDiagU T e0 i + (iterFree T A ω e0 k).recU i := by
  induction k with
  | zero =>
    have : (iterFree T A ω e0 0).recU i = 0 := E.ze.U i
    rw [this, add_zero]; rfl
  | succ k ih =>
    have i1 := ih (by omega) (alarm_mono (A := A) ω (by rw [E.D.stE, E.D.alE]) (Nat.le_succ k) hal) (iter_act_sub ω e0 k ha)
    cases step_at (A := A) E.D ω hk hal with
    | quiet c rd rd' he hh => rw [he]; exact i1
    | edit V f pe ph Z dE dH he hh gE gH zE zH edE edH cE cH zA vA zC =>
      have h1 : (iterFree T A ω e0 (k + 1)).recU i = (iterFree T A ω e0 k).recU i +
          (if i ∈ (iterFree T A ω e0 (k + 1)).curSt.activeSet then
            tileDiagU T (iterFree T A ω e0 (k + 1)) i - tileDiagU T (iterFree T A ω e0 k) i else 0) := by rw [he]; rfl
      rw [h1, ite_eq_left ha, i1]; ring

/-- The running inverse of the exact run is one cumulative update. -/
lemma full_e (E : Ent T X δ B R e0 h0) (ω : TileOmega P H T) {k : ℕ} (hk : k ≤ T.numSlots)
    (hal : (iterFree T A ω e0 k).spatialAlarm = false)
    (hu : ∀ j ≤ k, IsUnit (cumDivisor T e0 (iterFree T A ω e0 j)).det) :
    (iterFree T A ω e0 k).fullG = woodburyUpdateRes e0.fullG (iterFree T A ω e0 k).editedSet
      (iterFree T A ω e0 k).cumDiagShift := by
  induction k with
  | zero =>
    have h1 : (iterFree T A ω e0 0).editedSet = ∅ := E.D.edE
    rw [h1, wood_empty]; rfl
  | succ k ih =>
    have hal0 := alarm_mono (A := A) ω (by rw [E.D.stE, E.D.alE]) (Nat.le_succ k) hal
    have i1 := ih (by omega) hal0 fun j hj => hu j (by omega)
    have R0 := rel_at (A := A) E.D ω (by omega : k ≤ T.numSlots) hal0
    have u0 := hu k (by omega)
    have u1 := hu (k + 1) le_rfl
    cases step_at (A := A) E.D ω hk hal with
    | quiet c rd rd' he hh => rw [he]; exact i1
    | edit V f pe ph Z dE dH he hh gE gH zE zH edE edH cE cH zA vA zC =>
      have s1 : (iterFree T A ω e0 (k + 1)).editedSet = (iterFree T A ω e0 k).editedSet ∪ Z := by rw [he]; exact edE
      have c1 : (iterFree T A ω e0 (k + 1)).cumDiagShift = fun i => (iterFree T A ω e0 k).cumDiagShift i + dE i := by
        rw [he]; exact cE
      have g1 : (iterFree T A ω e0 (k + 1)).fullG = woodburyUpdateRes (iterFree T A ω e0 k).fullG Z dE := by
        rw [he]; exact gE
      have v1 : IsUnit (dvs e0.fullG (iterFree T A ω e0 (k + 1)).editedSet
        (iterFree T A ω e0 (k + 1)).cumDiagShift).det := u1
      rw [s1, c1] at v1
      rw [g1, i1, s1, c1]
      exact wood_comp _ _ _ _ _ (fun z hz => (R0.cumS z hz).1) zE u0 v1

/-- The running inverse is the inverse of the running operator. -/
lemma op_full (E : Ent T X δ B R e0 h0) (ω : TileOmega P H T) {k : ℕ} (hk : k ≤ T.numSlots)
    (hal : (iterFree T A ω e0 k).spatialAlarm = false)
    (hu : ∀ j ≤ k, IsUnit (cumDivisor T e0 (iterFree T A ω e0 j)).det) :
    tilePhysOp T (iterFree T A ω e0 k) * (iterFree T A ω e0 k).fullG = 1 := by
  have R' := rel_at (A := A) E.D ω hk hal
  rw [op_fac E R', full_e E ω hk hal hu, Matrix.mul_assoc,
    wood_mul _ _ _ (fun z hz => (R'.cumS z hz).1) (hu k le_rfl), E.G.opE]

end Tel

/-! ### The free run from an initial state -/

section Run
variable {st0 : GlobalStageState H.L} {m : Torus3D H.L → ℝ} {σ : Torus3D H.L → Bool}
  {h0 : TileExecState P H T} {η C0 C1 u0 ρ N : ℝ} {K : RowConst}

/-- Data of the exact trial used for its blocks: coordinates at entry, the constants of the row bounds,
the metric bound at the prefixes without alarm. -/
structure RunData (T : TileConfig P H s l) (A η C0 C1 : ℝ) (K : RowConst) (st0 : GlobalStageState H.L)
    (m : Torus3D H.L → ℝ) (σ : Torus3D H.L → Bool) (ω : TileOmega P H T) : Prop where
  coord : EntryCoord T η C0 σ (preSiteM T st0 m) (preMass st0 m)
  small : CoordSmall P H η
  rows : RowFits K T A C1
  L_big : 4 * (Nat.ceil (2 * K.b) + 2) + 2 < H.L
  met : ∀ k ≤ T.numSlots, (iterFree T A ω (initTileExecStateM T st0 m σ) k).spatialAlarm = false →
    MetricOK K.b (iterFree T A ω (initTileExecStateM T st0 m σ) k)

variable {ω : TileOmega P H T}

lemma RunData.site (D : RunData T A η C0 C1 K st0 m σ ω) {k : ℕ} (hk : k ≤ T.numSlots)
    (hal : (iterFree T A ω (initTileExecStateM T st0 m σ) k).spatialAlarm = false) (v : Torus3D H.L)
    (hv : ((iterFree T A ω (initTileExecStateM T st0 m σ) k).curSt.site v).kind ≠ .terminal) :
    SiteOK P H s P.c_r P.C_r P.c_A P.C_A (C0 + P.C_A + 1) ((iterFree T A ω (initTileExecStateM T st0 m σ) k).savedSign v)
      ((iterFree T A ω (initTileExecStateM T st0 m σ) k).curSt.site v)
      ((iterFree T A ω (initTileExecStateM T st0 m σ) k).portMass v) :=
  siteOK_of_stInv D.small D.coord (runTileFreeM_inv T st0 m σ A ω k hk hal) v hv

lemma RunData.decay (D : RunData T A η C0 C1 K st0 m σ ω) {k : ℕ} (hk : k ≤ T.numSlots)
    (hal : (iterFree T A ω (initTileExecStateM T st0 m σ) k).spatialAlarm = false) :
    (msOf (iterFree T A ω (initTileExecStateM T st0 m σ) k)).Decay K.g₀ K.g (2 * K.ν) :=
  decay_of_metric D.L_big (coordOK_state D.rows (D.site hk hal)) (D.met k hk hal)

/-- **Invertibility along the free run.** -/
theorem unit_run (D : RunData T A η C0 C1 K st0 m σ ω) {k : ℕ} (hk : k ≤ T.numSlots)
    (hal : (iterFree T A ω (initTileExecStateM T st0 m σ) k).spatialAlarm = false) :
    IsUnit (tilePhysOp T (iterFree T A ω (initTileExecStateM T st0 m σ) k)).det := by
  have hC := coordOK_state D.rows (D.site hk hal)
  have := (msOf (iterFree T A ω (initTileExecStateM T st0 m σ) k)).op_isUnit D.L_big
    (fun i hi => K.hc.trans_le (hC i hi).2.2) subset_rfl (D.met k hk hal)
  rwa [msOf_op] at this

/-- **`BlkHyp` for the exact free run.** -/
theorem blkHyp_run (E : Ent T X δ B R (initTileExecStateM T st0 m σ) h0) (D : RunData T A η C0 C1 K st0 m σ ω)
    (hz : SizeC T X η)
    (hlag : ∀ i ∈ (initTileExecStateM T st0 m σ : TileExecState P H T).curSt.activeSet,
      ‖tileDiagU T (initTileExecStateM T st0 m σ) i‖ ≤ u0)
    (hcap : CapK A (T.K_0 ∩ (initTileExecStateM T st0 m σ : TileExecState P H T).curSt.activeSet)
      (initTileExecStateM T st0 m σ : TileExecState P H T))
    (hfar : ∀ x ∈ casR T, ∀ y, y ∉ T.Q_0 → ρ ≤ dR x y)
    (hn : BlkNum T X (u0 + 2 * T.t ^ Freedman.sPar) (5 / 2 * A)
      ((K.g * Real.exp (-(K.ν * ρ))) ^ 2 * Zsum (2 * K.ν)) N) :
    BlkHyp T X A (initTileExecStateM T st0 m σ) ω := by
  intro k hk hal hB hDv V hV
  have hk' : k ≤ T.numSlots := hk.le
  set e0 : TileExecState P H T := initTileExecStateM T st0 m σ with he0
  have hop := op_full E ω hk' hal fun j hj => (hDv j hj).1
  have R' := rel_at (A := A) E.D ω hk' hal
  have hs := D.site hk' hal
  have hd := D.decay hk' hal
  have hL3 : 3 ≤ H.L := by have := D.L_big; omega
  have hres : (msOf (iterFree T A ω e0 k)).res = (iterFree T A ω e0 k).fullG := by
    unfold MassState.res; rw [msOf_op]; exact Matrix.inv_eq_right_inv hop
  have hK : ∀ {i : Torus3D H.L}, i ∈ casR T → i ∈ (iterFree T A ω e0 k).curSt.activeSet →
      i ∈ T.K_0 ∩ e0.curSt.activeSet := fun hi ha => Finset.mem_inter.2 ⟨casR_K0 hi, R'.act0 ha⟩
  refine blk_of_state E.D.hX (u := u0 + 2 * T.t ^ Freedman.sPar) (g := 5 / 2 * A)
    (τ := (K.g * Real.exp (-(K.ν * ρ))) ^ 2 * Zsum (2 * K.ν)) ?_ hL3 hz.q hz.w hz.cr hn hV
  refine ⟨fun i hi => (hs i (mem_act.1 hi)).r_lo, fun i hi => (hs i (mem_act.1 hi)).r_hi,
    fun i hi => (hs i (mem_act.1 hi)).A_lo, fun i hi => (hs i (mem_act.1 hi)).A_hi,
    fun i hi => (hs i (mem_act.1 hi)).mass_lo, fun i hi => (hs i (mem_act.1 hi)).mass_hi, fun i hi ha => ?_, hop,
    fun i hi ha => ?_, fun i hi ha j hj hb => ?_, fun i hi ha => ?_⟩
  · have := (R'.crd i (E.G.QB hi) (mem_act.1 ha)).sqE
    rwa [← siteA_eq] at this
  · rw [lag_tel E ω hk' hal i ha]
    exact (norm_add_le _ _).trans (add_le_add (hlag i (R'.act0 ha)) ((hB k le_rfl).U i (E.G.cQ hi)))
  · rw [pass_tel E ω hk' hal i j]
    have h1 := (hcap i (hK hi ha) j (hK hj hb)).1
    have h2 := (hB k le_rfl).passU i (hK hi ha) j (hK hj hb)
    refine (norm_add_le _ _).trans ?_
    linarith
  · refine row_sq_le_of_decay _ _ i K.ν_pos fun j hj => ?_
    obtain ⟨ja, jq⟩ := Finset.mem_sdiff.1 hj
    have h1 := (hd i ha j ja).2
    rw [hres] at h1
    have h2 := mul_le_mul_of_nonneg_left (hfar i hi j jq) K.ν_pos.le
    have h3 : 2 * K.ν * (ResetGeom.torusL1Dist H.L i j : ℝ) = K.ν * dR i j + K.ν * dR i j := by unfold dR; ring
    have h4 : 0 ≤ K.g := by unfold RowConst.g; have := K.hc; positivity
    calc _ ≤ _ := h1
      _ ≤ K.g * Real.exp (-(K.ν * ρ) + -(K.ν * dR i j)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by rw [h3]; linarith)) h4
      _ = _ := by rw [Real.exp_add]; ring

end Run

end

end Anderson3D.GapTrans
