import Anderson3D.GapTransInd

/-!
# Deleted blocks of the stored trial

`BlkOK` (inverses of the deleted blocks `1 - K_VV`, `D_VV`) is known for the exact trial (`BlkHyp`). Here the same for
the trial from the stored entering state, at every prefix up to which the stored tests hold.

* `StBlk T X st V`: `kVV`, `dVV` invertible, inverses at most `4` (operator norm) and `X^63` (entries), `X = 1/t`.
* `PassTo T X A cT cS cP h0 run K`: no alarm, record bounds `cT`, `cS`, `cP` and divisor bound `X^100` up to `K`.
* `exact_of_pass`: then the exact run has the outer bounds and `BlkOK` up to `K`.
* `stored_blk`: then `StBlk` at `K` for every admissible `V` (`DelP` of the stored state). The constants may be up to
  `16/15`, `8/15`, `8/15`: this covers the thresholds `1/κ`, `1/(2κ)` and `κ` with `κ` in `[15/16, 1]`.
* `StoredEntry T X A B Er rec m' σ'`: the stored entering data belong to some exact trial with the inputs `TrialIn`,
  `TransSmall`. `StoredEntry.blk`: `StBlk` along `locRun`; only the stored run occurs in it.
* `passTo_of_trialBound`: an accepted stored trial meets `PassTo` at every prefix.
* `trialIn_sweep`, `SweepEntries`: `TrialIn` and `StoredEntry` for all first trials and retries of a stored sweep, from the
  hypotheses of `soundPrefixes_stored`.

No constant depends on the tile, the volume, the horizon or the energy.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open Anderson3D.GapTrans Anderson3D.GapALegal Anderson3D.GapCRow Anderson3D.GapCGlue Anderson3D.OrdinaryTile.GapAPre
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {X δ A cT cS cP : ℝ}
  {B R : Finset (Torus3D H.L)} {e0 h0 e h : TileExecState P H T}

/-- Deleted blocks of a stored state: invertible, inverses at most `4` and `X^63`. -/
structure StBlk (T : TileConfig P H s l) (X : ℝ) (st : TileExecState P H T) (V : Finset (PortIdx T)) : Prop where
  kU : IsUnit (kVV T st V).det
  kB : Traces.OpNormLe (kVV T st V)⁻¹ 4
  dU : IsUnit (dVV T st V).det
  dB : ∀ i j, |(dVV T st V)⁻¹ i j| ≤ X ^ 63

/-- **The tests hold up to the prefix `K`**, with entering state `h0`. -/
structure PassTo (T : TileConfig P H s l) (X A cT cS cP : ℝ) (h0 : TileExecState P H T)
    (run : ℕ → TileExecState P H T) (K : ℕ) : Prop where
  no_alarm : (run K).spatialAlarm = false
  records : ∀ j ≤ K, RecBound T A cT cS cP (T.K_0 ∩ h0.curSt.activeSet) (run j)
  div : ∀ j ≤ K, DivOK T (X ^ 100) h0 (run j)

/-- `outer_of_mid` with room for the factor. -/
lemma outer_of_pass (g : GapC T X A) (hX : 2 ≤ X) {K : Finset (Torus3D H.L)} (hR : RecN T K (X ^ 1000)⁻¹ e h)
    (h1 : cT ≤ 16 / 15) (h2 : cS ≤ 8 / 15) (h3 : cP ≤ 8 / 15) (hm : RecBound T A cT cS cP K h) :
    RecBound T A 2 (3 / 5) 1 K e := by
  have q := eta_le hX
  have qA := eta_le_A g hX
  have q2 : (X ^ 1000)⁻¹ ≤ 1 / 2 * (X ^ 600)⁻¹ := by
    have e1 : 2 * X ^ 600 ≤ X ^ 1000 := (two_mul_pow_le hX 600).trans (pow_le_pow_X hX (by norm_num))
    have e2 : 0 < 2 * X ^ 600 := by positivity
    calc (X ^ 1000)⁻¹ ≤ (2 * X ^ 600)⁻¹ := inv_anti₀ e2 e1
      _ = _ := by rw [mul_inv]; norm_num
  obtain ⟨p1, p2, p3, p4⟩ := g.scale
  have hA := g.A1
  have t1 := mul_le_mul_of_nonneg_right h1 p1.le
  have t2 := mul_le_mul_of_nonneg_right h1 p2.le
  have t3 := mul_le_mul_of_nonneg_right h2 p3.le
  have t4 := mul_le_mul_of_nonneg_right h1 p4.le
  have t5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ A by linarith)
  constructor
  · exact fun i hi j hj => near_norm (hR.W i hi j hj) (hm.W i hi j hj) (by linarith [g.gs])
  · exact fun i hi => near_norm (hR.U i hi) (hm.U i hi) (by linarith [g.gs])
  · exact fun i hi => near_norm (E := ℝ) (hR.H4 i hi) (hm.H4 i hi) (by linarith [g.gh])
  · intro i hi; linarith [(abs_le.mp (hR.S i hi)).2, hm.S i hi, g.gd]
  · exact near_norm hR.J hm.J (by linarith [g.ga])
  · exact near_norm hR.Lf hm.Lf (by linarith [g.ga])
  · exact fun i hi j hj => near_norm (hR.passU i hi j hj) (hm.passU i hi j hj) (by linarith)
  · exact fun i hi j hj => near_norm (hR.passW i hi j hj) (hm.passW i hi j hj) (by linarith)

/-- **The exact run up to the prefix `K`** from the stored tests up to `K`. -/
theorem exact_of_pass (E : Ent T X δ B R e0 h0) (g : GapC T X A) (ω : TileOmega P H T) (hB : BlkHyp T X A e0 ω)
    (h1 : cT ≤ 16 / 15) (h2 : cS ≤ 8 / 15) (h3 : cP ≤ 8 / 15) {K : ℕ} (hK : K ≤ T.numSlots)
    (hp : PassTo T X A cT cS cP h0 (fun n => iterFree T A ω h0 n) K) :
    (iterFree T A ω e0 K).spatialAlarm = false ∧ DivTo T X A ω e0 h0 K ∧
      (∀ j ≤ K, DivOK T (2 * X ^ 100) e0 (iterFree T A ω e0 j)) ∧
      ∀ j ≤ K, RecBound T A 2 (3 / 5) 1 (T.K_0 ∩ e0.curSt.activeSet) (iterFree T A ω e0 j) := by
  have hX := E.D.hX
  have hal : (iterFree T A ω e0 K).spatialAlarm = false := (relD_run (A := A) E.D ω K hK).1.symm.trans hp.no_alarm
  have al : ∀ j ≤ K, (iterFree T A ω e0 j).spatialAlarm = false := fun j hj =>
    alarm_mono ω (by rw [E.D.stE, E.D.alE]) hj hal
  have hdiv : DivTo T X A ω e0 h0 K := Or.inr hp.div
  have hD : ∀ j ≤ K, DivOK T (2 * X ^ 100) e0 (iterFree T A ω e0 j) := fun j hj =>
    (green_near E.D E.G ω (hj.trans hK) (al j hj) (hdiv.mono hj)).1
  have hmr : ∀ j ≤ K, RecBound T A cT cS cP (T.K_0 ∩ e0.curSt.activeSet) (iterFree T A ω h0 j) :=
    fun j hj => by have := hp.records j hj; rwa [← pass_eq E]
  have key : ∀ k ≤ K, (∀ j < k, ∀ V, DelP T (iterFree T A ω e0 j) V → BlkOK T X (iterFree T A ω e0 j) V) ∧
      ∀ j ≤ k, RecBound T A 2 (3 / 5) 1 (T.K_0 ∩ e0.curSt.activeSet) (iterFree T A ω e0 j) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hb : ∀ j < 0, ∀ V, DelP T (iterFree T A ω e0 j) V → BlkOK T X (iterFree T A ω e0 j) V :=
        fun j hj => absurd hj (Nat.not_lt_zero j)
      refine ⟨hb, fun j hj => ?_⟩
      rw [Nat.le_zero.mp hj]
      exact outer_of_pass g hX (rec_run' E ω (Nat.zero_le _) (al 0 hk) (hdiv.mono hk) hb).1 h1 h2 h3 (hmr 0 hk)
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hb : ∀ j < k + 1, ∀ V, DelP T (iterFree T A ω e0 j) V → BlkOK T X (iterFree T A ω e0 j) V := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | h'
        · exact i1 j h'
        · subst h'
          exact hB j (by omega) (al j (by omega)) i2 fun i hi => hD i (by omega)
      refine ⟨hb, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j (k + 1) with h' | h'
      · exact i2 j (by omega)
      · obtain rfl : j = k + 1 := by omega
        exact outer_of_pass g hX (rec_run' E ω (hk.trans hK) (al _ hk) (hdiv.mono hk) hb).1 h1 h2 h3 (hmr _ hk)
  exact ⟨hal, hdiv, hD, (key K le_rfl).2⟩

/-- Admissible deleted ports of the stored state are admissible for the exact one. -/
lemma delP_exact (Q : Pre T X δ B R e0 h0 e h) {V : Finset (PortIdx T)} (hV : DelP T h V) : DelP T e V := by
  obtain ⟨Z, h1, h2, h3⟩ := hV
  exact ⟨Z, fun z hz => ⟨by rw [← Q.rel.kind z (Q.Gn.KB (casR_K0 (h1 z hz).2))]; exact (h1 z hz).1, (h1 z hz).2⟩,
    fun p hp => ⟨(h2 p hp).1, by rw [← Q.mass2_eq p]; exact (h2 p hp).2⟩, h3⟩

/-- **Transfer of the deleted blocks at one state.** -/
theorem stBlk_of_pre (Q : Pre T X δ B R e0 h0 e h) {V : Finset (PortIdx T)} (hV : BlkOK T X e V) : StBlk T X h V := by
  have hX := Q.hX
  have hδ := Q.hδ
  have hη : 0 ≤ X ^ 929 * δ := mul_nonneg (by linarith [one_le_pow_X hX 929]) hδ
  have hη' : 0 ≤ X ^ 1091 * δ := mul_nonneg (by linarith [one_le_pow_X hX 1091]) hδ
  have hX20 : 0 ≤ X ^ 20 := by linarith [one_le_pow_X hX 20]
  have hsm : 2 * (2 * (X ^ 42 * (X ^ 929 * δ))) ≤ 1 := by
    have h1 := (small_of hX hδ Q.E.hs (n := 971) (m := 2) (by norm_num)).trans (half_ge_inv hX)
    rw [show X ^ 42 * (X ^ 929 * δ) = X ^ 971 * δ by rw [← mul_assoc, ← pow_add]]; linarith
  have hsm' : 2 * (X ^ 42 * X ^ 20 * (X ^ 42 * (X ^ 1091 * δ))) ≤ 1 := by
    have h1 := (small_of hX hδ Q.E.hs (n := 1195) (m := 2) (by norm_num)).trans (half_ge_inv hX)
    have e1 : X ^ 42 * X ^ 20 * (X ^ 42 * (X ^ 1091 * δ)) = X ^ 1195 * δ := by
      rw [← pow_add, ← mul_assoc (X ^ 42), ← pow_add, ← mul_assoc, ← pow_add]
    rw [e1]; linarith
  obtain ⟨u, k, _⟩ := inv_pert (B := kVV T h V) hη (Q.cardV V) hV.kU hV.kB (fun i j => by
    rw [kVV_apply, kVV_apply, sub_sub_sub_cancel_left, norm_sub_rev]
    exact (Q.K_near i.1 j.1).2.2) hsm
  have hnear : ∀ i j, |dVV T e V i j - dVV T h V i j| ≤ X ^ 1091 * δ := fun i j =>
    (lap_near hX hδ Q.cardP (fun a b => Q.w_near a b) i.1 j.1).2.2
  have d := inv_pert_real (B := dVV T h V) hη' hX20 (Q.cardV V) hV.dU hV.dB hnear hsm'
  have hKc : Traces.OpNormLe (cpx (dVV T e V))⁻¹ (X ^ 42 * X ^ 20) := by
    rw [cpx_inv hV.dU]
    refine opNormLe_of_entryN hX20 (Q.cardV V) fun i j => ?_
    change ‖(((dVV T e V)⁻¹ i j : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real]; exact hV.dB i j
  have du := (inv_pert (B := cpx (dVV T h V)) hη' (Q.cardV V) ((cpx_unit _).2 hV.dU) hKc (fun i j => by
    change ‖((dVV T e V i j : ℝ) : ℂ) - ((dVV T h V i j : ℝ) : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact hnear i j) hsm').1
  refine ⟨u, Traces.opNormLe_mono k (by norm_num), (cpx_unit _).1 du, fun i j => (d i j).1.trans ?_⟩
  rw [← pow_add]; exact two_mul_pow_le hX 62

/-- **Deleted blocks of the stored trial** at a prefix up to which its tests hold. -/
theorem stored_blk (E : Ent T X δ B R e0 h0) (g : GapC T X A) (ω : TileOmega P H T) (hB : BlkHyp T X A e0 ω)
    (h1 : cT ≤ 16 / 15) (h2 : cS ≤ 8 / 15) (h3 : cP ≤ 8 / 15) {K : ℕ} (hK : K < T.numSlots)
    (hp : PassTo T X A cT cS cP h0 (fun n => iterFree T A ω h0 n) K) {V : Finset (PortIdx T)}
    (hV : DelP T (iterFree T A ω h0 K) V) : StBlk T X (iterFree T A ω h0 K) V := by
  obtain ⟨a1, a2, a3, a5⟩ := exact_of_pass E g ω hB h1 h2 h3 hK.le hp
  have Q := pre_at E ω hK.le a1 a2
  exact stBlk_of_pre Q (hB K hK a1 a5 a3 V (delP_exact Q hV))

/-- **The stored entering data belong to an exact trial** with the inputs of the comparison. -/
def StoredEntry (T : TileConfig P H s l) (X A : ℝ) (B : Finset (Torus3D H.L)) (Er : ℝ) (rec : Torus3D H.L → SiteData)
    (m' : Torus3D H.L → ℝ) (σ' : Torus3D H.L → Bool) : Prop :=
  ∃ (η C1 u0 ρ N : ℝ) (K : RowConst) (st : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (σ : Torus3D H.L → Bool),
    GapTrans.TrialIn T X η A u0 K B Er st m σ rec m' σ' ∧ TransSmall T X η A C1 u0 ρ N K

/-- **Deleted blocks of the stored run, for the stored run alone**: if its tests hold at all prefixes up to `n` and there
is no alarm, all admissible blocks at `n` are invertible with inverses at most `4` and `X^63`. -/
theorem StoredEntry.blk {Er : ℝ} {rec : Torus3D H.L → SiteData} {m' : Torus3D H.L → ℝ} {σ' : Torus3D H.L → Bool}
    (I : StoredEntry T X A B Er rec m' σ') (h1 : cT ≤ 16 / 15) (h2 : cS ≤ 8 / 15) (h3 : cP ≤ 8 / 15)
    (ω : TileOmega P H T) {n : ℕ} (hn : n < T.numSlots)
    (hp : PassTo T X A cT cS cP (locInit T B Er rec m' σ') (fun n => locRun T B Er rec m' σ' A n ω) n)
    {V : Finset (PortIdx T)} (hV : DelP T (locRun T B Er rec m' σ' A n ω) V) :
    StBlk T X (locRun T B Er rec m' σ' A n ω) V := by
  obtain ⟨η, C1, u0, ρ, N, K, st, m, σ, I1, I2⟩ := I
  obtain ⟨δ, R, E, hB, _⟩ := I1.core I2 ω
  exact stored_blk E I2.gap ω hB h1 h2 h3 hn hp hV

/-- A trial which passes the whole test passes it up to every prefix. -/
theorem passTo_of_trialBound {Er : ℝ} {rec : Torus3D H.L → SiteData} {m' : Torus3D H.L → ℝ}
    {σ' : Torus3D H.L → Bool} {ω : TileOmega P H T} {cD : ℝ} (hX : X = T.t⁻¹) (hD : cD ≤ 1)
    (h : TrialBound T A cT cS cP cD fun n => locRun T B Er rec m' σ' A n ω) {n : ℕ} (hn : n ≤ T.numSlots) :
    PassTo T X A cT cS cP (locInit T B Er rec m' σ') (fun n => locRun T B Er rec m' σ' A n ω) n := by
  have hp : T.t ^ (-100 : ℝ) = X ^ 100 := by
    rw [Real.rpow_neg T.t_pos.le, hX, inv_pow]
    congr 1
    exact_mod_cast Real.rpow_natCast T.t 100
  have h0 : (locInit T B Er rec m' σ' : TileExecState P H T).stopped = (locInit T B Er rec m' σ').spatialAlarm := rfl
  refine ⟨alarm_mono (A := A) (ini := locInit T B Er rec m' σ') ω h0 hn h.no_alarm,
    fun j hj => h.records j (hj.trans hn), fun j hj => ⟨h.div_unit j (hj.trans hn),
      Traces.opNormLe_mono (h.div_le j (hj.trans hn)) ?_⟩⟩
  rw [hp]
  exact mul_le_of_le_one_left (by rw [hX]; exact pow_nonneg (inv_nonneg.2 T.t_pos.le) _) hD

/-- `1 / t` in `StoredEntry` is the inverse clock. -/
lemma StoredEntry.X_eq {Er : ℝ} {rec : Torus3D H.L → SiteData} {m' : Torus3D H.L → ℝ} {σ' : Torus3D H.L → Bool}
    (I : StoredEntry T X A B Er rec m' σ') : X = T.t⁻¹ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, I2⟩ := I
  exact I2.gap.hXt

/-! ### All trials of a stored sweep -/

section Stored
variable {Ω : Type} {sch : SweepSchedule P H Ω s} {ω : Ω} {D : SweepLoc sch} {st0 : GlobalStageState H.L}
  {u v En : ℝ} {p0 : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)} {τ τ' hz : Torus3D H.L → Bool}
  {η C1 u0 ρ₀ N : ℝ} {K : RowConst} {c ν ρ r δc ε₀ R₀ η₀ : ℝ} {Kc nB : ℕ}

/-- **The inputs of all trials of the stored sweep**, first trials and retries, from the hypotheses of
`soundPrefixes_stored` and its conclusion. -/
theorem trialIn_sweep (hs : s < H.m) (hV : SweepScheduleValid sch) (hD : SweepLocOK D)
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
    (hS : SoundPrefixes sch ω (sweepDec D u v ω p0 En) st0) (hC : TrialsCommitted sch ω (sweepDec D u v ω p0 En) st0)
    (j : ℕ) (hj : j < sch.order.length) :
    let acc := prefixAccM sch ω (sweepDec D u v ω p0 En) st0 j
    let q := (sweepPre D u v ω p0 j).2 En
    GapTrans.TrialIn (sch.cfg sch.order[j]) X η sch.A_pass u0 K (D.B sch.order[j]) (sweepRep D u v ω p0 En sch.order[j])
        acc.st acc.mass (sch.signOf acc.st) (fun i => (q i).site) (fun i => (q i).mass) (fun i => D.sg (q i).site.a) ∧
      GapTrans.TrialIn (sch.retryCfg sch.order[j]) X η sch.A_pass u0 K (D.B sch.order[j])
        (sweepRep D u v ω p0 En sch.order[j]) (rollbackM sch acc sch.order[j]) acc.mass
        (sch.signOf (rollbackM sch acc sch.order[j])) (rejectRec (sch.cfg sch.order[j]).Q_test fun i => (q i).site)
        (fun i => (q i).mass) (fun i => D.sg (q i).site.a) := by
  intro acc q
  have hB : SoundBefore sch ω (sweepDec D u v ω p0 En) st0 j := fun i hi _ => ⟨hS i hi, hC.retry _⟩
  have hSt : StoredEq sch acc q := storedEq_prefix hV.order_nodup hD u v ω p0 En st0 hst j hj.le
  obtain ⟨hc1, hc2, hc3⟩ := hcell j hj
  have hI := swInv_before (j := j) hV hT (fun i hi hij ha => ((hB i hi hij).1.accept_outer ha).no_alarm)
    (fun i hi hij => (hB i hi hij).2) j le_rfl hj.le
  have hE : acc.st.E = En := (prefixAccM_E j hj.le).trans hEn
  have hA : RecAgree (D.B sch.order[j]) (4 * ε₀) acc.st acc.mass (fun i => (q i).mass)
      (sch.signOf acc.st) (fun i => D.sg (q i).site.a) (fun i => (q i).site) :=
    ⟨fun i _ => hSt.site i, fun i _ hk => hSt.mass i hk,
      fun i _ => by rw [hD.sign, (eraseExact_eq_iff.mp (hSt.site i)).2.1], fun i _ hk => by
        rw [norm_sub_rev]; exact stored_of_swInv hs hη h0 hR hsm hε hprec hI i hk⟩
  have hA' : RecAgree (D.B sch.order[j]) (4 * ε₀) (rollbackM sch acc sch.order[j]) acc.mass
      (fun i => (q i).mass) (sch.signOf (rollbackM sch acc sch.order[j])) (fun i => D.sg (q i).site.a)
      (rejectRec (sch.cfg sch.order[j]).Q_test fun i => (q i).site) := by
    have h1 := recAgree_reject (Q := (sch.cfg sch.order[j]).Q_test) hA
    refine ⟨h1.site, h1.mass, fun i hi => ?_, h1.near⟩
    rw [← h1.sign i hi, hD.sign, hD.sign]
    congr 1
    unfold rollbackM markPending
    dsimp only
    split_ifs <;> rfl
  have hε4 : 0 ≤ 4 * ε₀ := by linarith
  have sub1 : trialCuts (sch.cfg sch.order[j]) (D.B sch.order[j]) (fun i => (q i).site)
      (fun i => (q i).mass) (fun i => D.sg (q i).site.a) Kc δc ⊆
      locTileCuts sch sch.order[j] (D.B sch.order[j]) (fun i => (q i).site)
        (fun i => (q i).mass) (fun i => D.sg (q i).site.a) Kc δc := Finset.subset_union_left
  have sub2 : trialCuts (sch.retryCfg sch.order[j]) (D.B sch.order[j])
      (rejectRec (sch.cfg sch.order[j]).Q_test fun i => (q i).site)
      (fun i => (q i).mass) (fun i => D.sg (q i).site.a) Kc δc ⊆
      locTileCuts sch sch.order[j] (D.B sch.order[j]) (fun i => (q i).site)
        (fun i => (q i).mass) (fun i => D.sg (q i).site.a) Kc δc := Finset.subset_union_right
  exact ⟨trialIn_of_entry (F _) (hent j hj hB) hA hε4 (by rw [hE]; exact fun x hx => hc1 x (sub1 hx))
      (by rw [hE]; exact fun hx => hc2 (sub1 hx)) fun hx => hc3 (sub1 hx),
    trialIn_of_entry (F' _) (hent' j hj hB) hA' hε4
      (by change Replay.sameCell _ acc.st.E _; rw [hE]; exact fun x hx => hc1 x (sub2 hx))
      (by change acc.st.E ∉ _; rw [hE]; exact fun hx => hc2 (sub2 hx)) fun hx => hc3 (sub2 hx)⟩

variable (D u v ω p0 En X) in
/-- `StoredEntry` for all trials of the stored sweep: the data are those which the decision `locDecision` tests. -/
def SweepEntries : Prop :=
  ∀ j (hj : j < sch.order.length),
    let q := (sweepPre D u v ω p0 j).2 En
    StoredEntry (sch.cfg sch.order[j]) X sch.A_pass (D.B sch.order[j]) (sweepRep D u v ω p0 En sch.order[j])
        (fun i => (q i).site) (fun i => (q i).mass) (fun i => D.sg (q i).site.a) ∧
      StoredEntry (sch.retryCfg sch.order[j]) X sch.A_pass (D.B sch.order[j]) (sweepRep D u v ω p0 En sch.order[j])
        (rejectRec (sch.cfg sch.order[j]).Q_test fun i => (q i).site) (fun i => (q i).mass) (fun i => D.sg (q i).site.a)

end Stored

end

end Anderson3D.AugSweep
