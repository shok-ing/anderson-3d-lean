import Anderson3D.AugSweepData
import Anderson3D.AugSweepExt

/-!
# The augmented sweep, part 23: the deterministic estimate for the run

One sample, one energy. All hypotheses are properties of the states of the sweep and of the next stage state.

* `RunSweep C ε sch ω d st0 st'`: entering state `BdryOK`; every tile has its committed trial; `PreCaps` at every prefix of
  every committed trial, first trial or retry; the error `ε` of the stored moduli; mass `q` at the end; (R9) for `st'`.
* `recAll`: the sum of the records of all tiles.
* **`sweep_det`**: for both squares there is a phase `V` such that the image of every bounded test under the kernel of `st'`
  differs from the main term by at most a constant times `√(#) (t^a₂ + ε) + ‖J‖ + √(#lost)`; `‖J‖` is a bound of
  `J` on bounded vectors. The constant depends on `k` and `C` only.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapALegal
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

set_option linter.unusedSectionVars false

/-! ## Larger constants -/

section Mono

variable {Ω μ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype μ] [DecidableEq μ]

lemma StartData.mono {a : Ω → ℝ} {N : Matrix Ω Ω ℂ} {Nb : Matrix Ω μ ℂ} {C : Matrix μ μ ℂ} {A : Finset Ω} {V : Ω → ℂ}
    {w : ℝ} {p : Ω → ℝ} {c c' : ℝ} (h : StartData a N Nb C A V w p c) (hc : c ≤ c') : StartData a N Nb C A V w p c' where
  one := h.one.trans hc
  a_nn := h.a_nn
  a_le x := (h.a_le x).trans hc
  a_zero := h.a_zero
  symN := h.symN
  row x := (h.row x).trans hc
  col x := (h.col x).trans hc
  colT x := (h.colT x).trans hc
  p_lo x hx := (inv_anti₀ h.pos hc).trans (h.p_lo x hx)
  p_hi x := (h.p_hi x).trans hc
  p_nn := h.p_nn
  ward := h.ward
  V_le := h.V_le
  w0 := h.w0
  w1 := h.w1

lemma EndData.mono {a a' : Ω → ℝ} {Me K' : Matrix (Ω ⊕ μ) (Ω ⊕ μ) ℂ} {S' : Finset (Ω ⊕ μ)} {c c' τ : ℝ}
    (h : EndData a a' Me K' S' c τ) (hc : c ≤ c') : EndData a a' Me K' S' c' τ :=
  ⟨h.τ0, fun i hi => (h.row i hi).trans hc, h.close, fun i hi => (h.wgt_le i hi).trans hc, h.wgt_close⟩

lemma SweepBlocks.mono {n : ℕ} {D : SweepData (Stk Ω μ) n} {N : Matrix Ω Ω ℂ} {Nb : Matrix Ω μ ℂ} {C : Matrix μ μ ℂ}
    {A Pv : Finset Ω} {a : Ω → ℝ} {θs V : Ω → ℂ} {w ε c c' : ℝ} (h : SweepBlocks D N Nb C A Pv a θs V w ε c)
    (hc : c ≤ c') : SweepBlocks D N Nb C A Pv a θs V w ε c' :=
  { h with Cθ0 := h.Cθ0.trans hc, θ_le := fun x hx => (h.θ_le x hx).trans hc }

end Mono

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ} {Ω : Type} {sch : SweepSchedule P H Ω s} {ω : Ω}
  {d : ∀ k, TileDecision sch k} {st0 st' : GlobalStageState H.L}

/-- What is used of one stage of the run. -/
structure RunSweep (C ε : ℝ) (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
    (st0 st' : GlobalStageState H.L) : Prop where
  bdry : BdryOK C st0
  clock : st0.t = H.clock s
  comm : TrialsCommitted sch ω d st0
  caps : CommittedCaps sch ω d st0 C
  small : PivSmall C (H.clock s)
  ε0 : 0 ≤ ε
  ε1 : ε ≤ C
  conv : ∀ y ∈ st0.activeSet, ConvErr (H.clock s) ε (st0.site y)
  mass_q : ∀ i ∈ (sweepRunM sch ω d st0).st.activeSet, (sweepRunM sch ω d st0).mass i = P.q
  sub : st'.activeSet ⊆ st0.activeSet
  close : ResetClose C st0 (sweepEndM sch ω d st0) st'

/-- The property of the committed trials used here. -/
def CapsProp (C : ℝ) : TrialProp P H s := fun T r =>
  (∀ n ≤ T.numSlots, PreCaps T C (r n)) ∧ (r T.numSlots).spatialAlarm = false

lemma RunSweep.all {C ε : ℝ} (h : RunSweep C ε sch ω d st0 st') : CommittedAll (CapsProp C) sch ω d st0 :=
  ⟨fun j hj ha => ⟨h.caps.first j hj ha, h.comm.no_alarm j hj ha⟩,
    fun j hj ha ω' hr => ⟨h.caps.retry j hj ha ω' hr, runTileFreeM_allAux_noAlarm _ (sch.hretry_aux _) _ _ _ _ _ _⟩⟩

lemma hq_ne (P : ScaleParams) : P.q ≠ 1 := P.hq_lt1.ne

lemma RunSweep.accInv {C ε : ℝ} (h : RunSweep C ε sch ω d st0 st') {j : ℕ} (hj : j ≤ sch.order.length) :
    AccInv st0 (prefixAccM sch ω d st0 j) := by
  induction j with
  | zero => exact accInv_init st0
  | succ j ih =>
    obtain ⟨l, T, st1, σ₁, ω₁, r, h1, h2, -⟩ := exists_commTrial h.comm.retry h.all (RingHom.id ℂ)
      (0 : Matrix (Torus3D H.L) (Torus3D H.L) ℂ) id (show j < sch.order.length from hj)
    exact accInv_step h1 (ih (Nat.le_of_succ_le hj)) (hq_ne P) h2.2

variable {k : ℕ}

/-- The damping, extended by one. -/
def ddE (st : GlobalStageState H.L) (x : Torus3D H.L) : ℝ := if x ∈ st.activeSet then (st.site x).rExact.im else 1

/-- **The path of the sweep with the facts at all its slots.** -/
theorem RunSweep.path {C ε : ℝ} (h : RunSweep C ε sch ω d st0 st') {κ : ℂ →+* ℂ} (iso : ∀ z, ‖κ z‖ = ‖z‖)
    (sh : Fin k → Diffu.Shape) :
    Path (SlotQ κ st0.activeSet (fun y => datA (H.clock s) (st0.site y)) (ddE st0) P.w ε (P.w * (3 / 2))
        (P.w * C ^ 3 * ((2 * k + 2 : ℝ) ^ 4 * (C ^ 2 / P.q))))
      (nodeM κ (Ust sh) bit (accM sch (SweepAccM.init sch.nT st0)))
      (nodeM κ (Ust sh) bit (accM sch (prefixAccM sch ω d st0 sch.order.length)))
      (∑ i ∈ Finset.range sch.order.length, recTile κ (Ust sh) bit sch ω d st0 i) := by
  refine sweep_path (ust_bit sh) (hq_ne P) h.comm.retry (fun j hj x hx => ?_) h.all
    (fun T r hT n hn => (hT.1 n hn).inv) (fun j hj l T st1 σ₁ ω₁ r h1 h2 n hn => ?_) le_rfl
  · rcases (h.accInv hj).mass x hx with h1 | h1 <;> rw [h1]
    · exact one_ne_zero
    · exact P.hq0.ne'
  · have hI := h.accInv hj.le
    have hc := h2.1 n hn.le
    have hal : (runTileFreeM T st1 (prefixAccM sch ω d st0 j).mass σ₁ sch.A_pass T.numSlots ω₁).spatialAlarm = false := by
      have := h2.2; rw [h1.run] at this; exact this
    obtain ⟨x, hx⟩ := stepRow_free T st1 _ σ₁ sch.A_pass ω₁ hal hn
    have hx' : StepRow (r n) (r (n + 1)) x := by rw [h1.run]; exact hx
    have hact : (r n).curSt.activeSet ⊆ st0.activeSet := (h1.act_sub n).trans hI.act
    obtain ⟨p1, p2⟩ := pivQ_of_caps (dι := Sum.elim (ddE st0) fun _ => 0) h.bdry.one hc h.small iso (ust_stack sh) (ust_bit sh) hact
      (fun y hy hm => (h1.fresh hI (hq_ne P) h2.2 hn.le hy).2 hm) h.conv (dd := ddE st0) (fun y hy => ite_eq_left hy)
      (fun y => rfl) hx'.mem (liveT (Ust sh) bit (r (n + 1)))
    exact ⟨x, hx', hc.symm, hc.mass_rem x hx'.mem, p1, p2,
      lostQ_of_row hx' (ust_bit sh) (ust_res sh) fun _ _ e => Sum.inl.inj e⟩

/-- The bound of the extension of a test. -/
def cExt (k : ℕ) (C : ℝ) : ℝ := C * (1 + 2 * C ^ 6 * (2 * k + 2) ^ 4)

/-- The constant of the deterministic estimate. -/
def cDet (k : ℕ) (C : ℝ) : ℝ := cSt k C + 4 * C ^ 3 + 2 * C * cSt k C * cExt k C

lemma cExt_pos {C : ℝ} (hC : 1 ≤ C) (k : ℕ) : 1 ≤ cExt k C := by
  unfold cExt
  have : 0 ≤ 2 * C ^ 6 * (2 * (k : ℝ) + 2) ^ 4 := by positivity
  nlinarith

/-- The sum of the records of all tiles. -/
def recAll (κ : ℂ →+* ℂ) (sh : Fin k → Diffu.Shape) (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
    (st0 : GlobalStageState H.L) : Matrix (Stk (Torus3D H.L) (Mix H.L k)) (Stk (Torus3D H.L) (Mix H.L k)) ℂ :=
  ∑ i ∈ Finset.range sch.order.length, recTile κ (Ust sh) bit sch ω d st0 i

/-- **The deterministic estimate for the run.** -/
theorem sweep_det {C ε : ℝ} (h : RunSweep C ε sch ω d st0 st') {κ : ℂ →+* ℂ} (hκ : (∀ z, κ z = z) ∨ ∀ z, κ z = star z)
    (sh : Fin k → Diffu.Shape) {j₀ : ℝ} (hj₀ : ∀ f : Stk (Torus3D H.L) (Mix H.L k) → ℂ, (∀ i, ‖f i‖ ≤ 1) →
      vecNorm (recAll κ sh sch ω d st0 *ᵥ f) ≤ j₀) :
    ∃ V : Torus3D H.L → ℂ, (∀ x, ‖V x‖ ≤ 1) ∧ ((∀ z, κ z = star z) → V = fun _ => 1) ∧
      (∀ x, V x = 0 ∨ V x = 1 ∨ V x = datA (H.clock s) (st0.site x) ^ 2 / (‖datA (H.clock s) (st0.site x)‖ : ℂ) ^ 2) ∧
      IsUnit (1 - (P.w : ℂ) • (Kk (recOf st0).a (obsN κ (recOf st0) st0.t) * Matrix.diagonal V)).det ∧
      ∀ φ : Torus3D H.L ⊕ Mix H.L k → ℂ, (∀ i, ‖φ i‖ ≤ 1) →
        vecNorm (dlt κ (recOf st0) (recOf st') sh st0.t V P.w φ) ≤ 20 * cDet k C ^ 7 *
          (Real.sqrt (Fintype.card (Torus3D H.L ⊕ Mix H.L k)) *
              (32 * (k + 1) * C ^ 2 * st0.t ^ rateExp + 3 * C ^ 3 * ε) + cExt k C * j₀ +
            Real.sqrt (liveO (recOf st0) sh \ liveO (recOf st') sh).card) := by
  classical
  have iso : ∀ z, ‖κ z‖ = ‖z‖ := fun z => by
    rcases hκ with h1 | h1 <;> rw [h1]
    exact norm_star z
  have hre : ∀ x : ℝ, κ (x : ℂ) = x := fun x => by
    rcases hκ with h1 | h1 <;> rw [h1]
    exact Complex.conj_ofReal x
  have hB := h.bdry
  have hC := hB.pos
  have hC1 := hB.one
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ht := hB.t0
  have ht1 : st0.t ≤ 1 := by
    have h1 := hB.t1
    have h2 : 1 ≤ C ^ 2 := one_le_pow₀ hC1
    nlinarith
  have hw0 : 0 ≤ P.w := P.hw_pos.le
  have hw1 : P.w ≤ 1 / 4 := P.hw_lt_quarter.le
  have hq : 3 / 4 ≤ P.q := by have := P.hwq; linarith
  have hq0 := P.hq0
  obtain ⟨n, D, e1, e2, e3, e4, e5, e6⟩ := h.path iso sh
  set α : Torus3D H.L → ℂ := fun y => datA (H.clock s) (st0.site y) with hα
  have hA : ∀ x, datA (H.clock s) (st0.site x) = st0.siteA x := fun x => by
    unfold datA GlobalStageState.siteA; rw [h.clock]
  have hmod : modA st0.activeSet α = (recOf st0).a := by
    funext x
    change (if x ∈ st0.activeSet then _ else _) = if x ∈ st0.activeSet then _ else _
    rw [hα]; dsimp only; rw [hA]
  -- start and end
  have hms : MassState.Matches (accM sch (SweepAccM.init sch.nT st0)) st0 := matches_start h.clock
  have hme := matches_end h.mass_q
  have hcs := cutRec_of_matches hms
  have hce := cutRec_of_matches hme
  have hps := padded_recOf hB.hL st0
  have hpe := padded_recOf hB.hL (sweepEndM sch ω d st0)
  have hm1 : ∀ x ∈ (accM sch (SweepAccM.init sch.nT st0)).act, (accM sch (SweepAccM.init sch.nT st0)).mass x = 1 :=
    fun x hx => by
      rw [hms.act_eq] at hx
      change (if x ∈ st0.activeSet then (1 : ℝ) else 0) = 1
      exact ite_eq_left hx
  have ht0' : 0 ≤ (accM sch (SweepAccM.init sch.nT st0)).t := by change 0 ≤ H.clock s; rw [← h.clock]; exact ht.le
  have hst : D.M 0 = stackM (obsN κ (recOf st0) st0.t) (obsB κ (recOf st0) sh st0.t) (obsC κ (recOf st0) sh st0.t) := by
    rw [e1, node_start sh hcs hps hre ht0' hm1, h.clock]; rfl
  have hend : (fun i j => D.M n (Sum.inr i) (Sum.inr j)) = obsK κ (recOf (sweepEndM sch ω d st0)) sh st0.t := by
    funext i j
    rw [e3, node_out sh hce hpe hre ht0', h.clock]; rfl
  have hSn : ∀ i, (Sum.inr i : Stk (Torus3D H.L) (Mix H.L k)) ∈ D.S n ↔ i ∈ liveO (recOf (sweepEndM sch ω d st0)) sh :=
    fun i => by rw [e4]; exact live_iff sh hce i
  have hbit : ∀ x, (bit x : Stk (Torus3D H.L) (Mix H.L k)) ∈ D.S 0 ↔ x ∈ st0.activeSet := fun x => by
    rw [e2]
    refine (live_bit sh x).trans ⟨fun h1 => hms.act_eq ▸ h1.1, fun h1 => ?_⟩
    have h2 : x ∈ (accM sch (SweepAccM.init sch.nT st0)).act := by rw [hms.act_eq]; exact h1
    exact ⟨h2, hm1 x h2⟩
  have hbend : ∀ x, (bit x : Stk (Torus3D H.L) (Mix H.L k)) ∉ D.S n := fun x hx => by
    rw [e4] at hx
    obtain ⟨h1, h2⟩ := (live_bit sh x).1 hx
    rw [prefixAccM_length] at h1 h2
    have h3 : x ∈ (sweepRunM sch ω d st0).st.activeSet := by rw [← ofAcc_act (H.clock s)]; exact h1
    change (if x ∈ (sweepRunM sch ω d st0).st.activeSet then (sweepRunM sch ω d st0).mass x else 0) = 1 at h2
    rw [ite_eq_left h3, h.mass_q x h3] at h2
    exact hq_ne P h2
  have hpad : ∀ i l, l ∉ D.S 0 → D.M 0 i l = 0 := fun i l hl => by
    rw [e2] at hl; rw [e1]
    exact ite_eq_right fun h1 => hl h1.2
  have hαb : ∀ x ∈ st0.activeSet, C⁻¹ ≤ ‖α x‖ ∧ ‖α x‖ ≤ C := fun x hx => by
    rw [hα]; dsimp only; rw [hA]; exact ⟨hB.A_lo x hx, hB.A_hi x hx⟩
  obtain ⟨Pv, θs, V, b1, b2, b3, b4⟩ := path_blocks hκ D e6 hst hpad hbit hbend hw0 (by linarith) hC1 hαb h.ε0 h.ε1
  rw [hmod] at b1
  -- constants
  have hSt : 1 ≤ cSt k C := by simpa using cSt_le (k := k) hC1 (show 0 ≤ 4 by norm_num)
  have hEx := cExt_pos hC1 k
  have hD1 : cSt k C ≤ cDet k C := by unfold cDet; have : 0 ≤ 2 * C * cSt k C * cExt k C := by positivity
                                      have : 0 ≤ C ^ 3 := by positivity
                                      linarith
  have hD2 : 4 * C ^ 3 ≤ cDet k C := by unfold cDet; have : 0 ≤ 2 * C * cSt k C * cExt k C := by positivity
                                        linarith
  have hD3 : 2 * C * cSt k C * cExt k C ≤ cDet k C := by unfold cDet; have : 0 ≤ C ^ 3 := by positivity
                                                         linarith
  have hS := hB.start iso sh b1.V_le hw0 hw1
  have hE := endData_of_close hB h.close h.sub ht1 iso sh
  rw [← hend] at hE
  refine ⟨V, b1.V_le, b4, fun x => ?_, ?_, fun φ hφ => ?_⟩
  · rcases b3 x with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1.2)
  · have hN : OpNormLe (-((P.w : ℂ) • (Kk (recOf st0).a (obsN κ (recOf st0) st0.t) * Matrix.diagonal V))) (P.w * (2 * 1)) := by
      have h1 := Traces.opNormLe_neg (Traces.opNormLe_smul (P.w : ℂ) (Traces.opNormLe_mul hS.K_op
        (Traces.opNormLe_diagonal V zero_le_one b1.V_le)))
      rwa [Complex.norm_real, Real.norm_of_nonneg hw0] at h1
    obtain ⟨Q, hQ1, -, -⟩ := HeatScores.exists_inv_one_add_of_opNormLe hN (by linarith)
    rw [← sub_eq_add_neg] at hQ1
    exact Matrix.isUnit_det_of_right_inverse hQ1
  · -- the extension
    set v := tstV (recOf st0).a (cutT (liveO (recOf st') sh) φ) with hv
    have hvC : ∀ i, ‖v i‖ ≤ C := fun i => by
      rcases i with x | i
      · change ‖(0 : ℂ)‖ ≤ C; rw [norm_zero]; exact hC.le
      · rw [hv, tstV_inr, norm_mul, Complex.norm_real]
        have h1 : ‖wgt (recOf st0).a i‖ ≤ C := by
          rcases i with x | m
          · change ‖(if x ∈ st0.activeSet then ‖st0.siteA x‖ else 0 : ℝ)‖ ≤ C
            split_ifs with hx
            · rw [norm_norm]; exact hB.A_hi x hx
            · rw [norm_zero]; exact hC.le
          · change ‖(1 : ℝ)‖ ≤ C; rw [norm_one]; exact hC1
        have h2 : ‖cutT (liveO (recOf st') sh) φ i‖ ≤ 1 := by
          unfold cutT; split_ifs
          · exact hφ i
          · rw [norm_zero]; exact zero_le_one
        exact (mul_le_mul h1 h2 (norm_nonneg _) hC.le).trans_eq (mul_one _)
    have hddp : ∀ x, 0 < ddE st0 x := fun x => by
      unfold ddE; split_ifs with hx
      · exact (inv_pos.2 hC).trans_le (hB.r_im x hx)
      · exact one_pos
    have hddC : ∀ x, ddE st0 x ≤ C := fun x => by
      unfold ddE; split_ifs with hx
      · exact (Complex.im_le_norm _).trans (hB.r_norm x hx)
      · exact hC1
    have hKr0 : 0 ≤ P.w * C ^ 3 * ((2 * k + 2 : ℝ) ^ 4 * (C ^ 2 / P.q)) := by positivity
    have hu : ∀ i, ‖D.ext v i‖ ≤ cExt k C := fun i => by
      refine (path_ext D e6 (by linarith) hKr0 hbend hddp hC.le hddC hC (fun i _ => hvC i) i).trans ?_
      unfold cExt
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC.le
      have hρ : (1 : ℝ) / 2 ≤ 1 - P.w * (3 / 2) := by linarith
      have h1 : P.w * C ^ 3 * ((2 * k + 2 : ℝ) ^ 4 * (C ^ 2 / P.q)) ≤ C ^ 5 * (2 * k + 2) ^ 4 := by
        have h2 : P.w / P.q ≤ 1 := by rw [div_le_one hq0]; linarith
        calc _ = P.w / P.q * (C ^ 5 * (2 * k + 2) ^ 4) := by field_simp
          _ ≤ 1 * (C ^ 5 * (2 * k + 2) ^ 4) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := one_mul _
      have h3 : P.w * C ^ 3 * ((2 * k + 2 : ℝ) ^ 4 * (C ^ 2 / P.q)) / (1 - P.w * (3 / 2)) ≤ 2 * (C ^ 5 * (2 * k + 2) ^ 4) := by
        rw [div_le_iff₀ (by linarith)]
        have h4 : 0 ≤ C ^ 5 * (2 * (k : ℝ) + 2) ^ 4 := by positivity
        nlinarith
      calc _ ≤ 2 * (C ^ 5 * (2 * k + 2) ^ 4) * C := mul_le_mul_of_nonneg_right h3 hC.le
        _ = _ := by ring
    have hEx0 : 0 < cExt k C := by linarith
    have hJ : vecNorm (D.Jtot *ᵥ D.ext v) ≤ cExt k C * j₀ := by
      have h1 := hj₀ (((cExt k C)⁻¹ : ℝ) • D.ext v) fun i => by
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.2 hEx0).le, inv_mul_le_one₀ hEx0]; exact hu i
      have h2 : D.Jtot *ᵥ D.ext v = fun i => (cExt k C : ℂ) * (recAll κ sh sch ω d st0 *ᵥ (((cExt k C)⁻¹ : ℝ) • D.ext v)) i := by
        funext i
        rw [e5, Matrix.mulVec_smul, Pi.smul_apply, Complex.real_smul]
        push_cast
        rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hEx0.ne')]; rfl
      rw [h2]
      refine (vecNorm_le_mul hEx0.le (w := recAll κ sh sch ω d st0 *ᵥ (((cExt k C)⁻¹ : ℝ) • D.ext v)) fun i => ?_).trans
        (mul_le_mul_of_nonneg_left h1 hEx0.le)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hEx0.le]
    have hsup : ∀ x, ‖((recOf st0).a x : ℂ) * ∑ l, D.M 0 (bit x) l * D.ext v l‖ ≤ cDet k C := fun x => by
      refine le_trans ?_ hD3
      have h1 : ∑ l, ‖D.M 0 (bit x) l‖ ≤ 2 * cSt k C := by
        rw [hst, Fintype.sum_sum_type]
        have h2 := hS.row x
        have h3 : 0 ≤ ∑ m, ‖obsB κ (recOf st0) sh st0.t x m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have h4 : ∑ i : Torus3D H.L ⊕ Mix H.L k, ‖stackM (obsN κ (recOf st0) st0.t) (obsB κ (recOf st0) sh st0.t)
            (obsC κ (recOf st0) sh st0.t) (bit x) (Sum.inr i)‖ =
              (∑ y, ‖obsN κ (recOf st0) st0.t x y‖) + ∑ m, ‖obsB κ (recOf st0) sh st0.t x m‖ := by
          rw [Fintype.sum_sum_type]; rfl
        have h5 : ∑ y : Torus3D H.L, ‖stackM (obsN κ (recOf st0) st0.t) (obsB κ (recOf st0) sh st0.t)
            (obsC κ (recOf st0) sh st0.t) (bit x) (Sum.inl y)‖ = ∑ y, ‖obsN κ (recOf st0) st0.t x y‖ := rfl
        rw [h4, h5]; linarith
      have h2 : ‖((recOf st0).a x : ℂ)‖ ≤ C := by
        rw [Complex.norm_real]
        change ‖(if x ∈ st0.activeSet then ‖st0.siteA x‖ else 0 : ℝ)‖ ≤ C
        split_ifs with hx
        · rw [norm_norm]; exact hB.A_hi x hx
        · rw [norm_zero]; exact hC.le
      have h3 : ‖∑ l, D.M 0 (bit x) l * D.ext v l‖ ≤ 2 * cSt k C * cExt k C := by
        refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h1 hEx0.le))
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hu l) (norm_nonneg _)
      rw [norm_mul]
      calc _ ≤ C * (2 * cSt k C * cExt k C) := mul_le_mul h2 h3 (norm_nonneg _) hC.le
        _ = _ := by ring
    have hsS : liveO (recOf st') sh ⊆ liveO (recOf (sweepEndM sch ω d st0)) sh := liveO_mono sh h.close.sub
    have key := det_end (b1.mono hD2) (hS.mono hD1) (liveData_rec (κ := κ) (recOf st0) sh st0.t) (hE.mono hD1)
      (fun i hi => (hSn i).2 (hsS hi)) (liveO_mono sh h.sub) (fun x hx hxP hx' => b2 x hx hxP ((hSn _).2 (hsS hx')))
      φ hφ hsup
    refine key.trans (mul_le_mul_of_nonneg_left ?_ (by have := hSt.trans hD1; positivity))
    exact add_le_add (add_le_add le_rfl hJ) le_rfl

end

end Anderson3D.AugSweep
