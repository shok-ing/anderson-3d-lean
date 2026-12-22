import Anderson3D.AugRunRows

/-!
# The law of a first trial given the past, for every event of the run

The finished proof has the conditional law of the numerical failure event `trialFailM` along the exact run
(`posFail_cyl_le`). Here is the same for every event that is a function of the states of the trial (`RunDet`): on the
history cylinder of a sample its probability is the one under the law `tileP` with the fed sites
`fedSites T st0 R0`, `R0` the coordinates of the tile that the past has read. The fed set need not be empty.

* `piece_prob_eq`: one tile, full space, an identity.
* `ownEv_cyl_eq`: along the sample's own run; the event may depend on the state before the tile.
* `tileEv_eq`: the same on `tileAtom`, the history cylinders of the exact run of all stages.
-/

namespace Anderson3D.AugSweep

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapAProb Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.OrdinaryTile.GapACond Anderson3D.GapLoc
open Anderson3D.GapCGlue
open AndersonTools

noncomputable section

lemma runDet_compl {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
    {K : Finset (Torus3D H.L)} {st0 : GlobalStageState H.L} {m : Torus3D H.L → ℝ} {σ : Torus3D H.L → Bool} {A : ℝ}
    {E : Finset (TileOmega P H T)} (h : RunDet T K st0 m σ A E) : RunDet T K st0 m σ A Eᶜ := fun ω₁ ω₂ e => by
  rw [Finset.mem_compl, Finset.mem_compl, h ω₁ ω₂ e]

lemma eventProb_compl' {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (Q : Replay.FiniteProductSpace ι V) (C E : Finset ((i : ι) → V i)) :
    Q.eventProb (C ∩ E) + Q.eventProb (C ∩ Eᶜ) = Q.eventProb C := by
  unfold Replay.FiniteProductSpace.eventProb
  rw [← Finset.sum_union]
  · congr 1
    ext ω
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    tauto
  · rw [Finset.disjoint_left]
    intro ω h1 h2
    exact Finset.mem_compl.1 (Finset.mem_inter.1 h2).2 (Finset.mem_inter.1 h1).2

lemma eventProb_univ' {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (Q : Replay.FiniteProductSpace ι V) (v : (i : ι) → V i) :
    Q.eventProb Finset.univ = 1 := by
  have h := Replay.FiniteProductSpace.eventProb_cylinder Q ∅ v
  rw [Finset.prod_empty] at h
  rw [← h]
  congr 1
  ext ω
  simp [Replay.FiniteProductSpace.cylinder]

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}

/-- **One tile.** `C` is a history cylinder that fixes the tile coordinates `R0` to `v` and reads no other coordinate of
the tile. -/
theorem piece_prob_eq {s l : ℕ} {T : TileConfig P H s l} (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T)
    (C : Finset (FullOmega H.L H.m PrivCoord PrivVal)) (hfix : ∀ ω ∈ C, ∀ c ∈ R0, E.pull ω c = v c)
    (hfresh : ResetGeom.dependsOnlyOn (Finset.univ \ E.freshReadCoords R0) C) (st0 : GlobalStageState H.L)
    (hist : HistOK T st0 R0 v) (m : Torus3D H.L → ℝ) (σ : Torus3D H.L → Bool) (A : ℝ) {F : Finset (TileOmega P H T)}
    (hF : RunDet T (passSet T st0) st0 m σ A F) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (C ∩ Finset.univ.filter fun ω => E.pull ω ∈ F) =
      (@tileP (histFeed T st0 R0 m) P H s l T).eventProb F *
        (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb C := by
  classical
  have key : ∀ {G : Finset (TileOmega P H T)}, RunDet T (passSet T st0) st0 m σ A G →
      (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (C ∩ Finset.univ.filter fun ω => E.pull ω ∈ G) ≤
      (@tileP (histFeed T st0 R0 m) P H s l T).eventProb G *
        (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb C := fun {G} hG => by
    have h := E.cyl_fail_le_of_fixed R0 v C hfix hfresh G hist.cylinder_pos
      (runDet_inter_cylinder_eq T (passSet_sub_K0 T st0) st0 R0 v hist m σ A hG).le
    refine le_trans (le_of_eq ?_) h
    congr 1
    ext ω
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 := key hF
  have h2 := key (runDet_compl hF)
  have h3 := eventProb_compl' (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv) C
    (Finset.univ.filter fun ω => E.pull ω ∈ F)
  have h4 := eventProb_compl' (@tileP (histFeed T st0 R0 m) P H s l T) Finset.univ F
  rw [Finset.univ_inter, Finset.univ_inter, eventProb_univ' _ v] at h4
  have h5 : (Finset.univ.filter fun ω : FullOmega H.L H.m PrivCoord PrivVal => E.pull ω ∈ F)ᶜ =
      Finset.univ.filter fun ω => E.pull ω ∈ Fᶜ := by
    ext ω
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h5] at h3
  refine le_antisymm h1 ?_
  have h6 : (@tileP (histFeed T st0 R0 m) P H s l T).eventProb Fᶜ =
      1 - (@tileP (histFeed T st0 R0 m) P H s l T).eventProb F := by linarith
  rw [h6] at h2
  linarith

variable {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L} {F : SeedFam P_priv I pSite} {A_pass : ℝ}
  {signOf : GlobalStageState H.L → Torus3D H.L → Bool}

/-- The event `ev`, a function of the state before the tile, in the first trial at position `j`. -/
def evAt (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
    (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length)
    (acc : FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT)
    (ev : SweepAccM H.L (sched F A_pass signOf s).nT →
      Finset (TileOmega P H ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]))) :
    Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  Finset.univ.filter fun ω => (sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω ∈ ev (acc ω)

/-- **Along the sample's own run**, on the history cylinder of `ω` at position `j`. -/
theorem ownEv_cyl_eq {s : Fin H.m} {D : SweepLoc (sched F A_pass signOf s)} (u v : ℝ)
    {st : FullOmega H.L H.m PrivCoord PrivVal → GlobalStageState H.L}
    {p : FullOmega H.L H.m PrivCoord PrivVal → (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)}
    {E0 : FullOmega H.L H.m PrivCoord PrivVal → Finset (FullCoord H.L H.m PrivCoord)} {E : ℝ}
    {Good : FullOmega H.L H.m PrivCoord PrivVal → Prop} (hD : SweepLocOK D) (hent : EntryConst Good st p E0 E)
    (hst : ∀ ω, StoredEq (sched F A_pass signOf s) (SweepAccM.init _ (st ω)) ((p ω).2 E))
    (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (hg : Good ω) (hE : EntryReadsOK F s (E0 ω) (st ω))
    (hal : ∀ i (hi : i < (sched F A_pass signOf s).order.length), i < j →
      (sweepDec D u v ω (p ω) E (sched F A_pass signOf s).order[i]).accept = true →
      (mainEndM (sched F A_pass signOf s) ω (ownAcc F A_pass signOf s D u v st p E i ω)
        (sched F A_pass signOf s).order[i]).spatialAlarm = false)
    (ev : SweepAccM H.L (sched F A_pass signOf s).nT →
      Finset (TileOmega P H ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])))
    (hev : let acc := ownAcc F A_pass signOf s D u v st p E j ω
      let T := (sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]
      RunDet T (passSet T acc.st) acc.st acc.mass (signOf acc.st) A_pass (ev acc)) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (ownAtom F A_pass signOf s D u v st p E0 E j ω ∩
          evAt F A_pass signOf s j hj (ownAcc F A_pass signOf s D u v st p E j) ev) =
      (@tileP (histFeed ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
          (ownAcc F A_pass signOf s D u v st p E j ω).st
          (histR0 F A_pass signOf s (ownHist F A_pass signOf s D u v st p E0 E j ω)
            (sched F A_pass signOf s).order[j])
          (ownAcc F A_pass signOf s D u v st p E j ω).mass) P H _ _
          ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])).eventProb
        (ev (ownAcc F A_pass signOf s D u v st p E j ω)) *
      (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (ownAtom F A_pass signOf s D u v st p E0 E j ω) := by
  have hist := histOK_sched F A_pass signOf s ω (sweepDec D u v ω (p ω) E) (st ω) (E0 ω) j hj
    (hE.at_prefix ω _ (st ω) hj.le) fun i hi hij x r hr => sweep_reads_prefix (sched F A_pass signOf s) ω _
      (st ω) (fun k => I.K0_sub_test s k false) hj.le hal i hi hij x r hr
  have h := piece_prob_eq (tileEmb F A_pass signOf s (sched F A_pass signOf s).order[j]) _ _ _
    (hist_fix F A_pass signOf s ω (ownHist F A_pass signOf s D u v st p E0 E j ω) _)
    (hist_fresh F A_pass signOf s ω (ownHist F A_pass signOf s D u v st p E0 E j ω) _) _ hist
    (ownAcc F A_pass signOf s D u v st p E j ω).mass
    (signOf (ownAcc F A_pass signOf s D u v st p E j ω).st) A_pass hev
  refine (congrArg _ (Finset.ext fun ω' => ?_)).trans h
  rw [Finset.mem_inter, Finset.mem_inter]
  refine and_congr_right fun h1 => ?_
  have h2 := ownAcc_const u v hD hent hst hg h1 hj.le
  constructor
  · intro h3
    have h4 := (Finset.mem_filter.1 h3).2
    rw [h2] at h4
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩
  · intro h3
    have h4 := (Finset.mem_filter.1 h3).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [h2]
    exact h4

variable {D : RunLoc fun s : Fin H.m => sched F A_pass signOf s} {e1 e2 : ResetFun H}
  {S0 : ℝ → GlobalStageState H.L} {bad : FullOmega H.L H.m PrivCoord PrivVal → Finset ℝ}

/-- The sites fed to the first trial at position `j` of the exact run, in the sample `ω`: the past has read their flip. -/
def runFed (D : RunLoc fun s : Fin H.m => sched F A_pass signOf s) (e1 e2 : ResetFun H) (S0 : ℝ → GlobalStageState H.L)
    (s : Fin H.m) (E : ℝ) (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) : Finset (Torus3D H.L) :=
  fedSites ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
    (runAcc F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω).st
    (histR0 F A_pass signOf s (runRd F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω) (sched F A_pass signOf s).order[j])

/-- **The law of a first trial of the exact run given the past.** On the history cylinder `tileAtom` of the sample `ω`,
an event `ev` of the states of the trial has the probability of the tile law with the fed sites `runFed`. -/
theorem tileEv_eq (hD : RunLocOK D P.u P.v) (hη : ∀ s ω, (D.clear s).η ω = fullOmegaTrueSign ω)
    (h0 : ∀ ω, ∀ E ∈ Set.Ioo P.u P.v, E ∉ bad ω → HasRec (S0 E) (fun x => ⟨eraseExact (D.r0 E x), 1, false⟩))
    (hsnd : ExSound D e1 e2 S0 bad) {s : Fin H.m} {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v) (hoff : E ∉ offSet D bad)
    (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length) (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (ev : SweepAccM H.L (sched F A_pass signOf s).nT →
      Finset (TileOmega P H ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])))
    (hev : let acc := runAcc F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω
      let T := (sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]
      RunDet T (passSet T acc.st) acc.st acc.mass (signOf acc.st) A_pass (ev acc)) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (tileAtom D e1 e2 S0 s (sched F A_pass signOf s).order[j] E ω ∩
          evAt F A_pass signOf s j hj (runAcc F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j) ev) =
      (@tileP (feedOf ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
          (runFed D e1 e2 S0 s E j hj ω) (runAcc F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω).mass) P H _ _
          ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])).eventProb
        (ev (runAcc F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω)) *
      (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (tileAtom D e1 e2 S0 s (sched F A_pass signOf s).order[j] E ω) := by
  have ha : ∀ (s' : Fin H.m) (n : ℕ), AlarmGood F A_pass signOf D P.u P.v e1 e2 (S0 E) E s' n ω :=
    fun s' _ i hi _ ha => ((hsnd ω s' E hE (off_bad hoff ω) i hi).accept_outer ha).no_alarm
  have hidx : (sched F A_pass signOf s).order.idxOf (sched F A_pass signOf s).order[j] = j :=
    (sched_valid F A_pass signOf s).order_nodup.idxOf_getElem j hj
  have hat : tileAtom D e1 e2 S0 s (sched F A_pass signOf s).order[j] E ω =
      runAtom F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω :=
    congrArg (fun i => runAtom F A_pass signOf D P.u P.v e1 e2 (S0 E) E s i ω) hidx
  rw [hat]
  exact ownEv_cyl_eq P.u P.v (hD.sweep s) (entryConst_run hD hE hη (h0 ω E hE (off_bad hoff ω)) s)
    (fun ω' => exState_storedEq hD (h0 ω E hE (off_bad hoff ω)) ω' s) j hj ω (off_good hoff s.val ω)
    (stReads_ok ω s.val s.isLt.le fun s' _ => ha s' _).entry (ha s _) ev hev

/-- The atom of a position is constant on itself, with the state before the tile. -/
theorem tileAtom_part (hD : RunLocOK D P.u P.v)
    (hη : ∀ s ω, (D.clear s).η ω = fullOmegaTrueSign ω)
    (h0 : ∀ ω, ∀ E ∈ Set.Ioo P.u P.v, E ∉ bad ω → HasRec (S0 E) (fun x => ⟨eraseExact (D.r0 E x), 1, false⟩))
    {s : Fin H.m} {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v) (hoff : E ∉ offSet D bad) (j : ℕ)
    (hj : j < (sched F A_pass signOf s).order.length) (ω ω' : FullOmega H.L H.m PrivCoord PrivVal)
    (hω : ω' ∈ tileAtom D e1 e2 S0 s (sched F A_pass signOf s).order[j] E ω) :
    tileAtom D e1 e2 S0 s (sched F A_pass signOf s).order[j] E ω' =
        tileAtom D e1 e2 S0 s (sched F A_pass signOf s).order[j] E ω ∧
      runAcc F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω' = runAcc F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω := by
  have hidx : (sched F A_pass signOf s).order.idxOf (sched F A_pass signOf s).order[j] = j :=
    (sched_valid F A_pass signOf s).order_nodup.idxOf_getElem j hj
  have hat : ∀ ω, tileAtom D e1 e2 S0 s (sched F A_pass signOf s).order[j] E ω =
      runAtom F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω := fun ω =>
    congrArg (fun i => runAtom F A_pass signOf D P.u P.v e1 e2 (S0 E) E s i ω) hidx
  refine ⟨(tileAtom_const hD hη h0 hE hoff hω).2, ?_⟩
  rw [hat] at hω
  exact runAcc_const hD hE hη (h0 ω E hE (off_bad hoff ω)) s hj.le (off_good hoff s.val ω) hω

end

end Anderson3D.AugSweep
