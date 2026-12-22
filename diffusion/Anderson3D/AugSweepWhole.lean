import Anderson3D.AugSweepPath
import Anderson3D.AugRunWood
import Anderson3D.BdrySweep

/-!
# The augmented sweep, part 15: the whole sweep as one elimination

The kernels and live sets of a whole committed sweep.

* `nodeM`: the stacked kernel and the live set of a mixed-mass state. It does not change by a rollback, by a conversion or
  between two tiles.
* `CommTrial`: a committed trial, a first trial or a retry, between the states before and after its tile, with its
  record `recTile`. `exists_commTrial` finds it, together with every property known for all committed trials.
* `sweep_path`: the slots of all committed trials, in their order, form one `Path` from the state before the sweep to the
  state after it. The sum of its records is the sum of the records of the tiles.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapALegal
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Node

variable {L : ℕ} [NeZero L]

/-- The kernel `√t G` on the active sites of a mixed-mass state. -/
def rawM (M : MassState L) : Matrix (Torus3D L) (Torus3D L) ℂ := fun i j =>
  if i ∈ M.act ∧ j ∈ M.act then (Real.sqrt M.t : ℂ) * M.res i j else 0

/-- The stacked kernel of a mixed-mass state. -/
def stackKM (κ : ℂ →+* ℂ) (U : Matrix ι (Torus3D L) ℂ) (M : MassState L) : Matrix ι ι ℂ := fun i l =>
  (U * rawM M * Uᵀ) i l * κ ((U * rawM M * Uᵀ) i l)

/-- The node of a mixed-mass state. -/
def nodeM (κ : ℂ →+* ℂ) (U : Matrix ι (Torus3D L) ℂ) (bit : Torus3D L → ι) (M : MassState L) : Node ι :=
  ⟨boxM (liveS U bit M.act M.mass) (stackKM κ U M), liveS U bit M.act M.mass⟩

lemma mem_liveS {U : Matrix ι (Torus3D L) ℂ} {bit : Torus3D L → ι} {act : Finset (Torus3D L)} {mass : Torus3D L → ℝ}
    {i : ι} : i ∈ liveS U bit act mass ↔ (∀ z, U i z ≠ 0 → z ∈ act) ∧ ∀ x, i = bit x → mass x = 1 := by
  simp [liveS]

lemma liveS_congr {U : Matrix ι (Torus3D L) ℂ} {bit : Torus3D L → ι} (hb : ∀ x, U (bit x) x ≠ 0)
    {act : Finset (Torus3D L)} {m m' : Torus3D L → ℝ} (h : ∀ x ∈ act, m x = m' x) :
    liveS U bit act m = liveS U bit act m' := by
  ext i
  rw [mem_liveS, mem_liveS]
  refine and_congr_right fun h1 => forall_congr' fun x => imp_congr_right fun hx => ?_
  rw [h x (h1 x (hx ▸ hb x))]

lemma nodeM_congr (κ : ℂ →+* ℂ) {U : Matrix ι (Torus3D L) ℂ} {bit : Torus3D L → ι} (hb : ∀ x, U (bit x) x ≠ 0)
    {M N : MassState L} (ha : N.act = M.act) (ht : N.t = M.t) (hm : ∀ x ∈ M.act, N.mass x = M.mass x)
    (hr : N.res = M.res) : nodeM κ U bit N = nodeM κ U bit M := by
  have h1 : rawM N = rawM M := by unfold rawM; rw [ha, ht, hr]
  have h2 : liveS U bit N.act N.mass = liveS U bit M.act M.mass := by rw [ha]; exact liveS_congr hb hm
  unfold nodeM stackKM
  rw [h1, h2]

lemma nodeM_same (κ : ℂ →+* ℂ) {U : Matrix ι (Torus3D L) ℂ} {bit : Torus3D L → ι} (hb : ∀ x, U (bit x) x ≠ 0)
    {M N : MassState L} (h : M.Same N) : nodeM κ U bit N = nodeM κ U bit M :=
  nodeM_congr κ hb h.act_eq h.t_eq (fun x _ => h.mass x) h.res_eq

end Node

section Trial

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- The node of a tile state is the node of its mixed-mass state. -/
lemma nodeT_eq (κ : ℂ →+* ℂ) {U : Matrix ι (Torus3D H.L) ℂ} {bit : Torus3D H.L → ι} (hb : ∀ x, U (bit x) x ≠ 0)
    {st : TileExecState P H T} (h : tilePhysOp T st * st.fullG = 1) :
    nodeT κ U bit st = nodeM κ U bit (ofExec T st) := by
  have ha : (ofExec T st).act = st.curSt.activeSet := ofAcc_act _ _ _
  have h1 : rawM (ofExec T st) = rawH T st := by
    unfold rawM rawH; rw [ha, ofExec_res h]; rfl
  have h2 : liveS U bit (ofExec T st).act (ofExec T st).mass = liveT U bit st := by
    rw [ha]; exact liveS_congr hb fun x hx => ite_eq_left hx
  unfold nodeT nodeM stackKM stackK
  rw [h1, h2]

/-- What a slot of a trial must satisfy so that its trial is a path. -/
structure SlotFacts (Q : Node ι → Option ι → ℂ → Finset ι → Prop) (κ : ℂ →+* ℂ) (U : Matrix ι (Torus3D H.L) ℂ)
    (bit : Torus3D H.L → ι) (st st' : TileExecState P H T) (x : Torus3D H.L) : Prop where
  row : StepRow st st' x
  sym : st.fullGᵀ = st.fullG
  mass : x ∈ st.curSt.activeSet → st.portMass x = 1
  den : x ∈ st.curSt.activeSet → 1 - pivA T κ st x * (rawH T st x x * κ (rawH T st x x)) ≠ 0
  prop : Q (nodeT κ U bit st) (pivO bit st x) (pivA T κ st x) (liveT U bit st')

/-- **The path of a trial.** -/
theorem trial_path {Q : Node ι → Option ι → ℂ → Finset ι → Prop} {κ : ℂ →+* ℂ} {U : Matrix ι (Torus3D H.L) ℂ}
    {bit : Torus3D H.L → ι} (hrow : ∀ x z, U (bit x) z = if z = x then 1 else 0) (hq : P.q ≠ 1)
    {run : ℕ → TileExecState P H T} (h : ∀ n < T.numSlots, ∃ x, SlotFacts Q κ U bit (run n) (run (n + 1)) x)
    {a : Node ι} {J : Matrix ι ι ℂ} (ha : Path Q a (nodeT κ U bit (run 0)) J) {n : ℕ} (hn : n ≤ T.numSlots) :
    Path Q a (nodeT κ U bit (run n)) (J + recSum κ U bit run n) := by
  induction n with
  | zero => unfold recSum; rw [Finset.sum_range_zero, add_zero]; exact ha
  | succ n ih =>
    obtain ⟨x, hx⟩ := h n hn
    unfold recSum
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (ih (by omega)).snoc (slot_of_step hrow hx.row hq hx.sym hx.mass hx.den) hx.prop

end Trial

section Sweep

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ} {Ω : Type}

/-- The record of the tile at position `j`: the records of all slots of its committed trial. -/
def recTile (κ : ℂ →+* ℂ) (U : Matrix ι (Torus3D H.L) ℂ) (bit : Torus3D H.L → ι) (sch : SweepSchedule P H Ω s) (ω : Ω)
    (d : ∀ k, TileDecision sch k) (st0 : GlobalStageState H.L) (j : ℕ) : Matrix ι ι ℂ :=
  if h : j < sch.order.length then
    if (d sch.order[j]).accept then
      recSum κ U bit (fun n => runTileFreeM (sch.cfg sch.order[j]) (prefixAccM sch ω d st0 j).st
        (prefixAccM sch ω d st0 j).mass (sch.signOf (prefixAccM sch ω d st0 j).st) sch.A_pass n
        (sch.seed sch.order[j] ω)) (sch.cfg sch.order[j]).numSlots
    else match (d sch.order[j]).retry with
      | some ω' => recSum κ U bit (fun n => runTileFreeM (sch.retryCfg sch.order[j])
          (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j]) (prefixAccM sch ω d st0 j).mass
          (sch.signOf (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])) sch.A_pass n ω')
          (sch.retryCfg sch.order[j]).numSlots
      | none => 0
  else 0

/-- **A committed trial** between the accumulators `acc` and `acc'`: the run `r` of the tile `T` from the state `st1`,
which is `acc.st` up to pending marks. -/
structure CommTrial (sch : SweepSchedule P H Ω s) (acc acc' : SweepAccM H.L sch.nT) {l : ℕ} (T : TileConfig P H s l)
    (st1 : GlobalStageState H.L) (σ₁ : Torus3D H.L → Bool) (ω₁ : TileOmega P H T) (r : ℕ → TileExecState P H T) :
    Prop where
  run : r = fun n => runTileFreeM T st1 acc.mass σ₁ sch.A_pass n ω₁
  site : ∀ x, ∃ p, st1.site x = withP (acc.st.site x) p
  E_eq : st1.E = acc.st.E
  end_site : acc'.st.site = (r T.numSlots).curSt.site
  end_mass : acc'.mass = (r T.numSlots).portMass
  end_E : acc'.st.E = acc.st.E

/-- **Every tile has its committed trial**, if every rejected tile has a retry. -/
theorem exists_commTrial {sch : SweepSchedule P H Ω s} {ω : Ω} {d : ∀ k, TileDecision sch k}
    {st0 : GlobalStageState H.L} (hr : ∀ k, (d k).accept = false → (d k).retry ≠ none) {Q : TrialProp P H s}
    (hQ : CommittedAll Q sch ω d st0) (κ : ℂ →+* ℂ) (U : Matrix ι (Torus3D H.L) ℂ) (bit : Torus3D H.L → ι) {j : ℕ}
    (hj : j < sch.order.length) :
    ∃ (l : ℕ) (T : TileConfig P H s l) (st1 : GlobalStageState H.L) (σ₁ : Torus3D H.L → Bool) (ω₁ : TileOmega P H T)
      (r : ℕ → TileExecState P H T),
      CommTrial sch (prefixAccM sch ω d st0 j) (prefixAccM sch ω d st0 (j + 1)) T st1 σ₁ ω₁ r ∧ Q T r ∧
        recTile κ U bit sch ω d st0 j = recSum κ U bit r T.numSlots := by
  have hstep := prefixAccM_succ sch ω d st0 j hj
  cases hacp : (d sch.order[j]).accept with
  | true =>
    refine ⟨_, sch.cfg sch.order[j], (prefixAccM sch ω d st0 j).st, _, sch.seed sch.order[j] ω, _,
      ⟨rfl, fun x => ⟨((prefixAccM sch ω d st0 j).st.site x).pending, rfl⟩, rfl, ?_, ?_, ?_⟩, hQ.first j hj hacp, ?_⟩
    · rw [hstep, tileStepM_accept sch ω _ _ _ hacp]; rfl
    · rw [hstep, tileStepM_accept sch ω _ _ _ hacp]; rfl
    · rw [hstep, tileStepM_accept sch ω _ _ _ hacp]
    · unfold recTile; rw [dite_eq_left hj, ite_eq_left hacp]
  | false =>
    cases hret : (d sch.order[j]).retry with
    | none => exact absurd hret (hr _ hacp)
    | some ω' =>
      refine ⟨_, sch.retryCfg sch.order[j], rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j], _, ω', _,
        ⟨rfl, fun x => ?_, rfl, ?_, ?_, ?_⟩, hQ.retry j hj hacp ω' hret, ?_⟩
      · unfold rollbackM markPending
        dsimp only
        split_ifs
        · exact ⟨true, rfl⟩
        · exact ⟨_, rfl⟩
      · rw [hstep, tileStepM_retry sch ω _ _ _ hacp ω' hret]; rfl
      · rw [hstep, tileStepM_retry sch ω _ _ _ hacp ω' hret]; rfl
      · rw [hstep, tileStepM_retry sch ω _ _ _ hacp ω' hret]; rfl
      · unfold recTile; rw [dite_eq_left hj, hacp, hret]; rfl

section Trial

variable {sch : SweepSchedule P H Ω s} {acc acc' : SweepAccM H.L sch.nT} {l : ℕ} {T : TileConfig P H s l}
  {st1 : GlobalStageState H.L} {σ₁ : Torus3D H.L → Bool} {ω₁ : TileOmega P H T} {r : ℕ → TileExecState P H T}

lemma CommTrial.act (h : CommTrial sch acc acc' T st1 σ₁ ω₁ r) : st1.activeSet = acc.st.activeSet := by
  ext x
  obtain ⟨p, hp⟩ := h.site x
  rw [mem_act, mem_act, hp]; rfl

lemma CommTrial.same (h : CommTrial sch acc acc' T st1 σ₁ ω₁ r) :
    (ofAcc (H.clock s) acc.st acc.mass).Same (ofAcc (H.clock s) st1 acc.mass) :=
  ⟨h.E_eq, rfl, fun x => by obtain ⟨p, hp⟩ := h.site x; change MassState.CoreEq (st1.site x) _; rw [hp]
                            exact ⟨rfl, rfl, rfl, rfl⟩,
    fun x => by change (if x ∈ st1.activeSet then _ else _) = _; rw [h.act]; rfl⟩

/-- **The trial starts at the node of the accumulator before it.** The conversion keeps the diagonal. -/
theorem CommTrial.node_start (h : CommTrial sch acc acc' T st1 σ₁ ω₁ r) (κ : ℂ →+* ℂ) {U : Matrix ι (Torus3D H.L) ℂ}
    {bit : Torus3D H.L → ι} (hb : ∀ x, U (bit x) x ≠ 0) (hm : ∀ x ∈ acc.st.activeSet, acc.mass x ≠ 0)
    (hinv : tilePhysOp T (r 0) * (r 0).fullG = 1) :
    nodeT κ U bit (r 0) = nodeM κ U bit (ofAcc (H.clock s) acc.st acc.mass) := by
  have hr0 : r 0 = initTileExecStateM T st1 acc.mass σ₁ := by rw [h.run]; rfl
  have hact : (r 0).curSt.activeSet = st1.activeSet := by rw [hr0]; exact preconvertStateM_activeSet _ _ _ _
  have hop : (ofExec T (r 0)).op = (ofAcc (H.clock s) st1 acc.mass).op := by
    rw [ofExec_op, hr0, tilePhysOp_initM T st1 acc.mass σ₁ (fun i hi =>
      hm i (h.act ▸ preconvSet_subset_active T st1 hi))]
    have h1 : (ofAcc (H.clock s) st1 acc.mass).diag = mixedDiag T.t st1 acc.mass := by
      funext i
      unfold MassState.diag mixedDiag ofAcc
      dsimp only
      cases hk : (st1.site i).kind with
      | terminal => rfl
      | coupled => rw [ite_eq_left (by simp [GlobalStageState.activeSet, hk])]; rfl
      | auxiliary => rw [ite_eq_left (by simp [GlobalStageState.activeSet, hk])]; rfl
    unfold MassState.op mixedOp
    rw [h1]; rfl
  rw [nodeT_eq κ hb hinv, ← nodeM_same κ hb h.same]
  refine nodeM_congr κ hb ?_ rfl (fun x hx => ?_) ?_
  · unfold ofExec; rw [ofAcc_act, ofAcc_act, hact]
  · rw [ofAcc_act] at hx
    change (if x ∈ (r 0).curSt.activeSet then (r 0).portMass x else 0) = if x ∈ st1.activeSet then acc.mass x else 0
    rw [hact, ite_eq_left hx, ite_eq_left hx, hr0, initM_portMass, ite_eq_left hx]
  · unfold MassState.res; rw [hop]

/-- **The trial ends at the node of the accumulator after it.** -/
theorem CommTrial.node_end (h : CommTrial sch acc acc' T st1 σ₁ ω₁ r) (κ : ℂ →+* ℂ) {U : Matrix ι (Torus3D H.L) ℂ}
    {bit : Torus3D H.L → ι} (hb : ∀ x, U (bit x) x ≠ 0)
    (hinv : tilePhysOp T (r T.numSlots) * (r T.numSlots).fullG = 1) :
    nodeT κ U bit (r T.numSlots) = nodeM κ U bit (ofAcc (H.clock s) acc'.st acc'.mass) := by
  rw [nodeT_eq κ hb hinv]
  have hE : (r T.numSlots).curSt.E = acc'.st.E := by
    rw [h.run, (tracked_runTileFreeM T st1 acc.mass σ₁ sch.A_pass T.numSlots ω₁).E_eq, h.end_E, ← h.E_eq]; rfl
  refine congrArg _ ?_
  unfold ofExec ofAcc
  have ha : (r T.numSlots).curSt.activeSet = acc'.st.activeSet := by
    ext x; rw [mem_act, mem_act, h.end_site]
  rw [hE, ha, h.end_site, h.end_mass]; rfl

end Trial

/-- **The whole sweep is one path.** `hfacts`: every slot of every committed trial satisfies `SlotFacts`. -/
theorem sweep_path {Q : Node ι → Option ι → ℂ → Finset ι → Prop} {κ : ℂ →+* ℂ} {U : Matrix ι (Torus3D H.L) ℂ}
    {bit : Torus3D H.L → ι} (hrow : ∀ x z, U (bit x) z = if z = x then 1 else 0) (hq : P.q ≠ 1)
    {sch : SweepSchedule P H Ω s} {ω : Ω} {d : ∀ k, TileDecision sch k} {st0 : GlobalStageState H.L}
    (hr : ∀ k, (d k).accept = false → (d k).retry ≠ none)
    (hm : ∀ j ≤ sch.order.length, ∀ x ∈ (prefixAccM sch ω d st0 j).st.activeSet, (prefixAccM sch ω d st0 j).mass x ≠ 0)
    {Pr : TrialProp P H s} (hP : CommittedAll Pr sch ω d st0)
    (hinv : ∀ {l : ℕ} (T : TileConfig P H s l) (r : ℕ → TileExecState P H T), Pr T r → ∀ n ≤ T.numSlots,
      tilePhysOp T (r n) * (r n).fullG = 1)
    (hfacts : ∀ j < sch.order.length, ∀ {l : ℕ} (T : TileConfig P H s l) (st1 : GlobalStageState H.L)
      (σ₁ : Torus3D H.L → Bool) (ω₁ : TileOmega P H T) (r : ℕ → TileExecState P H T),
      CommTrial sch (prefixAccM sch ω d st0 j) (prefixAccM sch ω d st0 (j + 1)) T st1 σ₁ ω₁ r → Pr T r →
        ∀ n < T.numSlots, ∃ x, SlotFacts Q κ U bit (r n) (r (n + 1)) x) {j : ℕ} (hj : j ≤ sch.order.length) :
    Path Q (nodeM κ U bit (accM sch (SweepAccM.init sch.nT st0))) (nodeM κ U bit (accM sch (prefixAccM sch ω d st0 j)))
      (∑ i ∈ Finset.range j, recTile κ U bit sch ω d st0 i) := by
  have hb : ∀ x, U (bit x) x ≠ 0 := fun x => by rw [hrow]; simp
  induction j with
  | zero => rw [Finset.sum_range_zero]; exact Path.refl _
  | succ j ih =>
    have hj' : j < sch.order.length := hj
    obtain ⟨l, T, st1, σ₁, ω₁, r, h, hPr, hrec⟩ := exists_commTrial hr hP κ U bit hj'
    rw [Finset.sum_range_succ, hrec]
    have h0 := ih hj'.le
    unfold accM at h0 ⊢
    rw [← h.node_start κ hb (hm j hj'.le) (hinv T r hPr 0 (Nat.zero_le _))] at h0
    rw [← h.node_end κ hb (hinv T r hPr _ le_rfl)]
    exact trial_path hrow hq (hfacts j hj' T st1 σ₁ ω₁ r h hPr) h0 le_rfl

end Sweep

end

end Anderson3D.AugSweep
