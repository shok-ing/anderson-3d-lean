import Anderson3D.GapTransEnt
import Anderson3D.GapALegalRowCut
import Anderson3D.GapLocSweep
import Anderson3D.GapAExec2Commit
import Anderson3D.GapCGlueSweep

/-!
# Transfer stored → exact, 21: one induction over the tiles of a sweep

`stored_of_swInv`: at a state with the site invariant of the sweep, `‖rStored - rExact‖` is at most `4` times
the bound at the start of the stage.  `soundBefore_all`: the induction, soundness and a committed retry
before position `j` give both at `j`.  `soundPrefixes_stored`: `SoundPrefixes` and `TrialsCommitted` of the
stored sweep; each input on a trial at `j` may use the positions before `j` only.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open Anderson3D.GapALegal Anderson3D.OrdinaryTile.GapAPre Anderson3D.GapCRow Anderson3D.GapCGlue
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ}

/-! ## 1. Stored precision inside a sweep -/

/-- The preconversion keeps the stored error. -/
lemma preconvert_stored {t : ℝ} (ht : t ≠ 0) (d : SiteData) :
    (preconvertSite t d).rStored - (preconvertSite t d).rExact = d.rStored - d.rExact := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  unfold preconvertSite
  split_ifs
  · dsimp only
    set w : ℝ := ‖Replay.A_coupled d.a t d.rStored‖ ^ 2 * (d.rStored / Replay.A_coupled d.a t d.rStored).re with hw
    have h1 : ((d.a : ℂ) - (t : ℂ) * d.rStored).re = d.a - t * d.rStored.re := by
      rw [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    have h2 : (⟨w, d.rStored.im⟩ : ℂ) = (w : ℂ) + d.rStored - (d.rStored.re : ℂ) := by
      apply Complex.ext <;> simp
    rw [h1, h2]
    push_cast
    field_simp
    ring
  · rfl

/-- **Stored precision at a site of the sweep.** -/
lemma stored_swSite {e sd : SiteData} {b b' h : Bool} {guard todo : Prop} {m ε₀ R₀ : ℝ} (hs : s < H.m)
    (hS : SwSite P H s e b b' h guard todo sd m) (hk : sd.kind ≠ .terminal) (hε : 0 ≤ ε₀)
    (hp : ‖e.rStored - e.rExact‖ ≤ ε₀)
    (hc : e.kind = .coupled → |e.a| ≤ H.lam ∧ ‖e.rExact‖ ≤ R₀ ∧ ‖e.rStored‖ ≤ R₀) (hsm : 4 * H.lam * R₀ ≤ 1) :
    ‖sd.rStored - sd.rExact‖ ≤ 4 * ε₀ := by
  cases hS with
  | old hk' m => exact absurd hk' hk
  | fresh hk' ht p hp' => exact hp.trans (by linarith)
  | coup hk' ht p hl =>
    obtain ⟨h1, h2, h3⟩ := hc hk'
    refine stored_update (Δ := Anderson3D.signVal (xor b (xor b b')) * Replay.reportMag P.σ P.q H.m (s + 1) - e.a)
      h2 h3 ?_ hsm (by linarith)
    have h4 := abs_reportVal_le H hs (Nat.succ_le_of_lt hs) (xor b (xor b b'))
    unfold Replay.reportVal at h4
    have h5 := abs_sub (Anderson3D.signVal (xor b (xor b b')) * Replay.reportMag P.σ P.q H.m (s + 1)) e.a
    linarith
  | aux hk' ht ξ p hp' =>
    change ‖(preconvertSite (H.clock s) e).rStored - (preconvertSite (H.clock s) e).rExact‖ ≤ _
    rw [preconvert_stored (H.clock_pos s).ne']
    exact hp.trans (by linarith)
  | term hk' sd h1 h3 m => exact absurd h1 hk

section Sweep
variable {Ω : Type} {sch : SweepSchedule P H Ω s} {ω : Ω} {d : ∀ k, TileDecision sch k}
  {st0 : GlobalStageState H.L} {τ τ' hz : Torus3D H.L → Bool} {ε₀ R₀ η₀ : ℝ}

/-- **Stored precision along the sweep**: at every active site of an accumulator with the site invariant. -/
theorem stored_of_swInv (hs : s < H.m) (hη : 0 ≤ η₀) (h0 : StageSites P H s R₀ η₀ st0) (hR : P.C_r ≤ R₀)
    (hsm : 4 * H.lam * R₀ ≤ 1) (hε : 0 ≤ ε₀)
    (hp : ∀ i ∈ st0.activeSet, ‖(st0.site i).rStored - (st0.site i).rExact‖ ≤ ε₀) {j : ℕ}
    {acc : SweepAccM H.L sch.nT} (hI : SwInv sch st0 τ τ' hz j acc) (i : Torus3D H.L)
    (hi : (acc.st.site i).kind ≠ .terminal) : ‖(acc.st.site i).rStored - (acc.st.site i).rExact‖ ≤ 4 * ε₀ := by
  have hS : SwSite P H s (st0.site i) (τ i) (τ' i) (hz i) (i ∈ acc.guards) (TodoAt sch j i)
    (acc.st.site i) (acc.mass i) := hI i
  have hk : (st0.site i).kind ≠ .terminal := hS.e_nonterm hi
  have hc : (st0.site i).kind = .coupled →
      |(st0.site i).a| ≤ H.lam ∧ ‖(st0.site i).rExact‖ ≤ R₀ ∧ ‖(st0.site i).rStored‖ ≤ R₀ := fun hc => by
    have h1 := h0.site i hk
    have h2 := h1.r_hi
    have h3 : |(st0.site i).a| ≤ H.lam := by
      rw [h1.rep hc]
      unfold siteRep
      exact abs_reportVal_le H hs (by rw [h0.clock i hk]; exact hs.le) _
    exact ⟨h3, by linarith, h0.stored i hc⟩
  have hact : i ∈ st0.activeSet := Finset.mem_filter.2 ⟨Finset.mem_univ i, hk⟩
  exact stored_swSite hs hS hi hε (hp i hact) hc hsm

/-- The same at the end of the sweep. -/
theorem stored_sweepEnd (hs : s < H.m) (hη : 0 ≤ η₀) (h0 : StageSites P H s R₀ η₀ st0) (hR : P.C_r ≤ R₀)
    (hsm : 4 * H.lam * R₀ ≤ 1) (hε : 0 ≤ ε₀)
    (hp : ∀ i ∈ st0.activeSet, ‖(st0.site i).rStored - (st0.site i).rExact‖ ≤ ε₀)
    (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' hz) (hC : TrialsCommitted sch ω d st0)
    (i : Torus3D H.L) (hi : ((sweepEndM sch ω d st0).site i).kind ≠ .terminal) :
    ‖((sweepEndM sch ω d st0).site i).rStored - ((sweepEndM sch ω d st0).site i).rExact‖ ≤ 4 * ε₀ := by
  have hI := swInv_before (j := sch.order.length) hV hT (fun i hi _ ha => hC.no_alarm i hi ha)
    (fun i _ _ ha => hC.retry _ ha) sch.order.length le_rfl le_rfl
  have hlast : prefixAccM sch ω d st0 sch.order.length = sweepRunM sch ω d st0 := by
    unfold prefixAccM sweepRunM; rw [List.take_length]
  rw [hlast] at hI
  rw [sweepEndM_site_kind] at hi
  have h1 := stored_of_swInv hs hη h0 hR hsm hε hp hI i hi
  have h2 : ((sweepEndM sch ω d st0).site i).rStored = ((sweepRunM sch ω d st0).st.site i).rStored ∧
      ((sweepEndM sch ω d st0).site i).rExact = ((sweepRunM sch ω d st0).st.site i).rExact := by
    change ((markPending _ _).site i).rStored = _ ∧ ((markPending _ _).site i).rExact = _
    unfold markPending
    dsimp only
    split_ifs <;> exact ⟨rfl, rfl⟩
  rw [h2.1, h2.2]; exact h1

/-- The energy is a label of the sweep. -/
lemma prefixAccM_E (j : ℕ) (hj : j ≤ sch.order.length) : (prefixAccM sch ω d st0 j).st.E = st0.E := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [prefixAccM_succ sch ω d st0 j hj, ← ih (by omega)]
    unfold tileStepM
    split_ifs
    · rfl
    · cases (d sch.order[j]).retry <;> rfl

/-! ## 2. The induction -/

variable (sch ω d st0) in
/-- Soundness and a committed retry at every position before `j`. -/
def SoundBefore (j : ℕ) : Prop :=
  ∀ i (hi : i < sch.order.length), i < j →
    TileSound sch ω (prefixAccM sch ω d st0 i) sch.order[i] (d sch.order[i]) ∧
      ((d sch.order[i]).accept = false → (d sch.order[i]).retry ≠ none)

variable (sch ω d st0) in
/-- The retry bound at position `j`: the failure event of the all-auxiliary trial is not everything. -/
def RetryBound (j : ℕ) (hj : j < sch.order.length) : Prop :=
  (OrdinaryTile.tileP (sch.retryCfg sch.order[j])).eventProb
    (trialFailM (sch.retryCfg sch.order[j]) (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])
      (prefixAccM sch ω d st0 j).mass (sch.signOf (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j]))
      sch.A_pass) < 1

/-- **The induction over the positions.** -/
theorem soundBefore_all
    (hstep : ∀ j (hj : j < sch.order.length), SoundBefore sch ω d st0 j →
      TileSound sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]))
    (hret : ∀ j (hj : j < sch.order.length), SoundBefore sch ω d st0 j → (d sch.order[j]).accept = false →
      RetryBound sch ω d st0 j hj) (j : ℕ) : SoundBefore sch ω d st0 j := by
  induction j with
  | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro i hi hij
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
    · exact ih i hi h
    · have h1 := hstep i hi ih
      refine ⟨h1, fun ha hn => ?_⟩
      obtain ⟨sd, hsd⟩ := exists_aux_seed _ (sch.hretry_aux _) _ _ _ _ (hret i hi ih ha)
      exact hsd (h1.none_event ha hn sd)

/-- Both conclusions of the induction. -/
theorem sound_of_step (hV : SweepScheduleValid sch)
    (hstep : ∀ j (hj : j < sch.order.length), SoundBefore sch ω d st0 j →
      TileSound sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]))
    (hret : ∀ j (hj : j < sch.order.length), SoundBefore sch ω d st0 j → (d sch.order[j]).accept = false →
      RetryBound sch ω d st0 j hj) : SoundPrefixes sch ω d st0 ∧ TrialsCommitted sch ω d st0 := by
  have h := soundBefore_all hstep hret sch.order.length
  refine ⟨fun j hj => (h j hj hj).1, fun j hj ha => ((h j hj hj).1.accept_outer ha).no_alarm, fun k ha => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hV.order_mem k)
  exact (h j hj hj).2 ha

end Sweep

/-! ## 3. The inputs of one trial -/

/-- **Entry facts of one exact trial**: coordinates, size of the auxiliary reports, lag, caps, metric. -/
structure EntryFacts {l : ℕ} (T : TileConfig P H s l) (X η A u0 b : ℝ) (st : GlobalStageState H.L)
    (m : Torus3D H.L → ℝ) (σ : Torus3D H.L → Bool) : Prop where
  coord : ∃ C0, EntryCoord T η C0 σ (preSiteM T st m) (preMass st m)
  aux : ∀ i, (preSiteM T st m i).kind = .auxiliary → |(preSiteM T st m i).a| ≤ X
  lag : ∀ i ∈ (initTileExecStateM T st m σ : TileExecState P H T).curSt.activeSet,
    ‖tileDiagU T (initTileExecStateM T st m σ) i‖ ≤ u0
  cap : CapK A (passSet T st) (initTileExecStateM T st m σ : TileExecState P H T)
  met0 : MetricOK b (initTileExecStateM T st m σ : TileExecState P H T)
  met : ∀ (ω : TileOmega P H T), ∀ k ≤ T.numSlots, (runTileFreeM T st m σ A k ω).spatialAlarm = false →
    MetricOK b (runTileFreeM T st m σ A k ω)

/-- **Fixed data of one trial**: numbers and geometry, independent of the state. -/
structure TrialFix {l : ℕ} (T : TileConfig P H s l) (B : Finset (Torus3D H.L)) (X δ ε η A C1 u0 ρ₀ N : ℝ)
    (K : RowConst) (c ν ρ r δc : ℝ) (Kc nB : ℕ) : Prop where
  small : TransSmall T X η A C1 u0 ρ₀ N K
  num : EntNum T X δ ε K.b c ν ρ r δc Kc nB
  geo : EntGeo T B X ρ r nB
  εδ : ε ≤ δ
  δX : X ^ 4900 * δ ≤ 1
  guard : GuardIn T B

section Trial
variable {l : ℕ} {T : TileConfig P H s l} {B : Finset (Torus3D H.L)} {X δ ε η A C1 u0 ρ₀ N : ℝ} {K : RowConst}
  {c ν ρ r δc Er : ℝ} {Kc nB : ℕ} {st : GlobalStageState H.L} {m m' : Torus3D H.L → ℝ} {σ σ' : Torus3D H.L → Bool}
  {rec : Torus3D H.L → SiteData}

/-- **`TrialIn` from the entry facts, the stored records and the cell of the energy.** -/
theorem trialIn_of_entry (F : TrialFix T B X δ ε η A C1 u0 ρ₀ N K c ν ρ r δc Kc nB)
    (E : EntryFacts T X η A u0 K.b st m σ) (hA : RecAgree B ε st m m' σ σ' rec) (hε : 0 ≤ ε)
    (hs : Replay.sameCell (trialCuts T B rec m' σ' Kc δc) st.E Er)
    (hE : st.E ∉ trialCuts T B rec m' σ' Kc δc) (he : Er ∉ trialCuts T B rec m' σ' Kc δc) :
    TrialIn T X η A u0 K B Er st m σ rec m' σ' := by
  obtain ⟨C0, hc⟩ := E.coord
  have hX := F.small.size.two
  have hεX : X ^ 4900 * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_left F.εδ (pow_nonneg (by linarith) _)).trans F.δX
  have hD : EntD T X ε B (initTileExecStateM T st m σ) (locInit T B Er rec m' σ') :=
    entD_init F.small.size hε hεX F.guard hA hc (fun v hv hk => preSiteM_slot v hv hk) fun i _ => E.aux i
  obtain ⟨R, hR⟩ := entG_init hD hc F.small.size.eta F.small.L_big E.met0 F.geo F.num hs hE he
  exact ⟨F.guard, ⟨C0, hc⟩, fun i _ => E.aux i,
    ⟨δ, R, F.num.δ0, F.δX, ⟨hA.site, hA.mass, hA.sign, fun i hi hk => (hA.near i hi hk).trans F.εδ⟩, hR⟩,
    E.lag, E.cap, E.met⟩

end Trial

/-! ## 4. The stored sweep -/

section Stored
variable {Ω : Type} {sch : SweepSchedule P H Ω s} {ω : Ω} {D : SweepLoc sch} {st0 : GlobalStageState H.L}
  {u v En : ℝ} {p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)} {τ τ' hz : Torus3D H.L → Bool}
  {X δ η A C1 u0 ρ₀ N : ℝ} {K : RowConst} {c ν ρ r δc ε₀ R₀ η₀ : ℝ} {Kc nB : ℕ}

/-- **Soundness of the stored sweep.**  `F`, `F'`: fixed data of the tiles and of the retries.  `hent`,
`hent'`: entry facts of the first trial and of the retry at `j`, from the positions before `j`.  `hcell`: the
energy and the representative of tile `j` lie in one cell of the cuts of tile `j` and off the cuts.  `hret`:
the retry bound at `j`, from the positions before `j`.  The stored records are those of the exact state by
`storedEq_prefix`, their precision is `4 ε₀`. -/
theorem soundPrefixes_stored (hs : s < H.m) (hV : SweepScheduleValid sch) (hD : SweepLocOK D)
    (hst : StoredEq sch (SweepAccM.init sch.nT st0) (p0.2 En)) (hEn : st0.E = En)
    (hT : SweepTruth sch ω st0 τ τ' hz) (hη : 0 ≤ η₀) (h0 : StageSites P H s R₀ η₀ st0) (hR : P.C_r ≤ R₀)
    (hsm : 4 * H.lam * R₀ ≤ 1) (hε : 0 ≤ ε₀)
    (hprec : ∀ i ∈ st0.activeSet, ‖(st0.site i).rStored - (st0.site i).rExact‖ ≤ ε₀)
    (F : ∀ k, TrialFix (sch.cfg k) (D.B k) X δ (4 * ε₀) η sch.A_pass C1 u0 ρ₀ N K c ν ρ r δc Kc nB)
    (F' : ∀ k, TrialFix (sch.retryCfg k) (D.B k) X δ (4 * ε₀) η sch.A_pass C1 u0 ρ₀ N K c ν ρ r δc Kc nB)
    (hcell : ∀ j (hj : j < sch.order.length),
      let q := (sweepPre D u v ω p0 j).2 En
      let C := locTileCuts sch sch.order[j] (D.B sch.order[j]) (fun i => (q i).site) (fun i => (q i).mass)
        (fun i => D.sg (q i).site.a) Kc δc
      Replay.sameCell C En (sweepRep D u v ω p0 En sch.order[j]) ∧ En ∉ C ∧
        sweepRep D u v ω p0 En sch.order[j] ∉ C)
    (hent : ∀ j (hj : j < sch.order.length), SoundBefore sch ω (sweepDec D u v ω p0 En) st0 j →
      EntryFacts (sch.cfg sch.order[j]) X η sch.A_pass u0 K.b (prefixAccM sch ω (sweepDec D u v ω p0 En) st0 j).st
        (prefixAccM sch ω (sweepDec D u v ω p0 En) st0 j).mass
        (sch.signOf (prefixAccM sch ω (sweepDec D u v ω p0 En) st0 j).st))
    (hent' : ∀ j (hj : j < sch.order.length), SoundBefore sch ω (sweepDec D u v ω p0 En) st0 j →
      EntryFacts (sch.retryCfg sch.order[j]) X η sch.A_pass u0 K.b
        (rollbackM sch (prefixAccM sch ω (sweepDec D u v ω p0 En) st0 j) sch.order[j])
        (prefixAccM sch ω (sweepDec D u v ω p0 En) st0 j).mass
        (sch.signOf (rollbackM sch (prefixAccM sch ω (sweepDec D u v ω p0 En) st0 j) sch.order[j])))
    (hret : ∀ j (hj : j < sch.order.length), SoundBefore sch ω (sweepDec D u v ω p0 En) st0 j →
      (sweepDec D u v ω p0 En sch.order[j]).accept = false →
        RetryBound sch ω (sweepDec D u v ω p0 En) st0 j hj) :
    SoundPrefixes sch ω (sweepDec D u v ω p0 En) st0 ∧ TrialsCommitted sch ω (sweepDec D u v ω p0 En) st0 := by
  refine sound_of_step hV (fun j hj hB => ?_) hret
  set d := sweepDec D u v ω p0 En with hd
  set acc := prefixAccM sch ω d st0 j with hacc
  have hidx : sch.order.idxOf sch.order[j] = j := hV.order_nodup.idxOf_getElem j hj
  have hSt : StoredEq sch acc ((sweepPre D u v ω p0 j).2 En) :=
    storedEq_prefix hV.order_nodup hD u v ω p0 En st0 hst j hj.le
  obtain ⟨hc1, hc2, hc3⟩ := hcell j hj
  have hd1 : d sch.order[j] = locDecision sch sch.order[j] (D.B sch.order[j]) (sweepRep D u v ω p0 En sch.order[j])
      (fun i => ((sweepPre D u v ω p0 j).2 En i).site) (fun i => ((sweepPre D u v ω p0 j).2 En i).mass)
      (fun i => D.sg ((sweepPre D u v ω p0 j).2 En i).site.a) (sch.seed sch.order[j] ω) := by
    rw [hd]; unfold sweepDec tileDec; rw [hidx]
  have hI := swInv_before (j := j) hV hT (fun i hi hij ha => ((hB i hi hij).1.accept_outer ha).no_alarm)
    (fun i hi hij => (hB i hi hij).2) j le_rfl hj.le
  have hE : acc.st.E = En := (prefixAccM_E j hj.le).trans hEn
  have hA : RecAgree (D.B sch.order[j]) (4 * ε₀) acc.st acc.mass (fun i => ((sweepPre D u v ω p0 j).2 En i).mass)
      (sch.signOf acc.st) (fun i => D.sg ((sweepPre D u v ω p0 j).2 En i).site.a)
      (fun i => ((sweepPre D u v ω p0 j).2 En i).site) :=
    ⟨fun i _ => hSt.site i, fun i _ hk => hSt.mass i hk,
      fun i _ => by rw [hD.sign, (eraseExact_eq_iff.mp (hSt.site i)).2.1], fun i _ hk => by
        rw [norm_sub_rev]; exact stored_of_swInv hs hη h0 hR hsm hε hprec hI i hk⟩
  have hA' : RecAgree (D.B sch.order[j]) (4 * ε₀) (rollbackM sch acc sch.order[j]) acc.mass
      (fun i => ((sweepPre D u v ω p0 j).2 En i).mass) (sch.signOf (rollbackM sch acc sch.order[j]))
      (fun i => D.sg ((sweepPre D u v ω p0 j).2 En i).site.a)
      (rejectRec (sch.cfg sch.order[j]).Q_test fun i => ((sweepPre D u v ω p0 j).2 En i).site) := by
    have h1 := recAgree_reject (Q := (sch.cfg sch.order[j]).Q_test) hA
    refine ⟨h1.site, h1.mass, fun i hi => ?_, h1.near⟩
    rw [← h1.sign i hi, hD.sign, hD.sign]
    congr 1
    unfold rollbackM markPending
    dsimp only
    split_ifs <;> rfl
  have hε4 : 0 ≤ 4 * ε₀ := by linarith
  have sub1 : trialCuts (sch.cfg sch.order[j]) (D.B sch.order[j]) (fun i => ((sweepPre D u v ω p0 j).2 En i).site)
      (fun i => ((sweepPre D u v ω p0 j).2 En i).mass) (fun i => D.sg ((sweepPre D u v ω p0 j).2 En i).site.a) Kc δc ⊆
      locTileCuts sch sch.order[j] (D.B sch.order[j]) (fun i => ((sweepPre D u v ω p0 j).2 En i).site)
        (fun i => ((sweepPre D u v ω p0 j).2 En i).mass) (fun i => D.sg ((sweepPre D u v ω p0 j).2 En i).site.a) Kc δc :=
    Finset.subset_union_left
  have sub2 : trialCuts (sch.retryCfg sch.order[j]) (D.B sch.order[j])
      (rejectRec (sch.cfg sch.order[j]).Q_test fun i => ((sweepPre D u v ω p0 j).2 En i).site)
      (fun i => ((sweepPre D u v ω p0 j).2 En i).mass) (fun i => D.sg ((sweepPre D u v ω p0 j).2 En i).site.a) Kc δc ⊆
      locTileCuts sch sch.order[j] (D.B sch.order[j]) (fun i => ((sweepPre D u v ω p0 j).2 En i).site)
        (fun i => ((sweepPre D u v ω p0 j).2 En i).mass) (fun i => D.sg ((sweepPre D u v ω p0 j).2 En i).site.a) Kc δc :=
    Finset.subset_union_right
  rw [hd1]
  refine tileSound_locDecision (F _).small (F' _).small
    (trialIn_of_entry (F _) (hent j hj hB) hA hε4 (by rw [hE]; exact fun x hx => hc1 x (sub1 hx))
      (by rw [hE]; exact fun hx => hc2 (sub1 hx)) fun hx => hc3 (sub1 hx))
    fun _ => trialIn_of_entry (F' _) (hent' j hj hB) hA' hε4
      (by change Replay.sameCell _ acc.st.E _; rw [hE]; exact fun x hx => hc1 x (sub2 hx))
      (by change acc.st.E ∉ _; rw [hE]; exact fun hx => hc2 (sub2 hx)) fun hx => hc3 (sub2 hx)

end Stored

end

end Anderson3D.GapTrans
