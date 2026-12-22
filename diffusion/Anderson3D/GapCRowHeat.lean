import Anderson3D.GapCRowCommit
import Anderson3D.GapBIn10

/-!
# Part C, rows after a commit, part 9: the local heat facts from the run

* `groupHeat_of_run` : `GapBIn.clearing_outcome` gives `GroupHeat` for every installed component.
  The installed values are the true ones, and no site of another group lies in the box.
* `commitRows_of_run` : the standing data `CommitRows` for the installed set `runV` and the failed set
  `runF` of the run, at an energy off the cuts.
-/

namespace Anderson3D.GapCRow

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.AdaptiveHeat
open Anderson3D.HeatExec Anderson3D.ResetGeom Anderson3D.Multiscale Anderson3D.GapB Anderson3D.GapBIn
open AndersonTools AndersonTools.Freedman

noncomputable section

/-- The box inverse depends on the diagonal inside the box only. -/
lemma cutExt_congr {L : ℕ} [NeZero L] {Q : Finset (Torus3D L)} {y y' : Torus3D L → ℂ} {E : ℝ}
    (h : ∀ x ∈ Q, y x = y' x) : cutExt Q y E = cutExt Q y' E := by
  have hM : cutSchrodingerMat L Q y E = cutSchrodingerMat L Q y' E := by
    ext i j
    simp only [cutSchrodingerMat, h i.1 i.2]
  funext i j
  unfold cutExt
  rw [hM]

/-- An installed site of the box of a core belongs to the group of the core. -/
lemma installed_in_box {P : ScaleParams} {H : HorizonConfig P} {st : GlobalStageState H.L}
    {V F : Finset (Torus3D H.L)} {leaf : Torus3D H.L → Prop} (Q : GapC.ClearingRule st V F leaf)
    (ht : 0 < st.t) (hent : HeatEntryClockOK P st.t)
    (hmet : ∀ x y : Torus3D H.L,
      (torusL1Dist H.L x y : ℝ) / 2 - P.C_met * st.t ^ (-(103 / 100 : ℝ)) ≤
        collapsedDist H.L st.terminalSet x y)
    {B : Finset (Torus3D H.L)} (hB : B ∈ Q.Succ) {v : Torus3D H.L} (hv : v ∈ V)
    (hvQ : v ∈ clearingCutBox H.L st.terminalSet B (clearingRInner st.t)) : v ∈ B ∪ Q.T_ext B := by
  obtain ⟨ht4, -, -, -, hpad, -⟩ := hent
  obtain ⟨b, hb, hd⟩ := clearingCutBox_pad_radius st.terminalSet B (clearingRInner st.t) hmet v hvQ
  have hd' : GapALegal.dR v b ≤ 10 * st.t ^ (-4 : ℝ) := by
    refine le_trans ?_ hpad
    unfold GapALegal.dR; exact_mod_cast hd
  have h0 : 0 ≤ st.t ^ (-4 : ℝ) := Real.rpow_nonneg ht.le _
  exact installed_group Q ht ht4 hB hb hv (by linarith)

/-- A box input used as a default value. -/
def trivialBox (L : ℕ) [NeZero L] (kf : Factor) : HeatBoxInput L where
  t := 1
  t_f := 0
  lam := 1
  A_bound := 1
  B0 := 0
  Q := {0}
  B := {0}
  A0 := {0}
  y0 := 0
  b_ext := 0
  r_ext := 0
  ht_pos := one_pos
  htf_nn := le_rfl
  htf_le_sq := by norm_num
  ht_le_lam := by norm_num
  hA_ge1 := le_rfl
  hB_ne := Finset.singleton_nonempty 0
  hB_sub_A0 := subset_rfl
  hA0_sub_Q := subset_rfl
  hQ_card := by simp
  hB_card := by simp
  κ := kf

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {privSite : PrivCoord → Torus3D H.L}
  {pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
  {node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ}

/-- **The local heat facts of an installed component**, for any installation rule whose exterior heats
are those of the decisions of the run. -/
theorem groupHeat_of_run (hrep : PostSweepReplay P H PrivCoord PrivVal privSite pre node) {B0 : ℕ}
    {C : ℝ} (hok : ∀ s : Fin H.m, s.val + 1 ≤ H.J_clear → HeatEntryClockOK P (H.clock (s.val + 1)))
    {s : Fin H.m} {ω : FullOmega H.L H.m PrivCoord PrivVal} {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hF : E ∉ (pre ω s).stageCuts) (hlam : H.lam ≤ (heatConstsOf P B0).lamStar)
    (hsmall : H.clock 0 ≤ (heatConstsOf P B0).tStar) (hC : 0 ≤ C) (hJ : s.val + 1 ≤ H.J_clear)
    (hU : ∀ y, E ∉ node ω s y) {V F : Finset (Torus3D H.L)} {leaf : Torus3D H.L → Prop}
    (Q : GapC.ClearingRule ((pre ω s).nextState E) V F leaf)
    (hdec : ∀ B ∈ Q.Succ, (runDec pre node B0 C ω s E (compAnchor B)).V.Nonempty ∧
      Q.T_ext B = (runDec pre node B0 C ω s E (compAnchor B)).V \ B)
    (hmet : ∀ x y : Torus3D H.L,
      (torusL1Dist H.L x y : ℝ) / 2 -
          P.C_met * ((pre ω s).nextState E).t ^ (-(103 / 100 : ℝ)) ≤
        collapsedDist H.L ((pre ω s).nextState E).terminalSet x y)
    {B : Finset (Torus3D H.L)} (hB : B ∈ Q.Succ) :
    ∃ (inp : HeatBoxInput H.L) (ΔG DG : Matrix (Torus3D H.L) (Torus3D H.L) ℂ),
      GroupHeat ((pre ω s).nextState E)
        (applySimultaneousCommit ((pre ω s).nextState E) P.σ (fullOmegaTrueSign ω) V F) B
        (Q.T_ext B) (cOut P C) inp ΔG DG := by
  classical
  obtain ⟨hst, hleg⟩ := (pre ω s).legal_next E hE hF
  have htc : ((pre ω s).nextState E).t = H.clock (s.val + 1) := by rw [hleg.t_eq, hst]
  have hEE : ((pre ω s).nextState E).E = E := hrep.energy ω s hJ E hE hF
  have ht : 0 < ((pre ω s).nextState E).t := htc ▸ H.clock_pos _
  have hent : HeatEntryClockOK P ((pre ω s).nextState E).t := htc ▸ hok s hJ
  obtain ⟨ctx, -, a, -, hbox, -, hgr, hv1, hv2, hout⟩ :=
    clearing_outcome hrep hok hE hF hlam hsmall hC hJ (Q.succ_sub hB) (hU (compAnchor B))
  obtain ⟨hne, hT⟩ := hdec B hB
  rcases hout with ⟨-, hd, hsucc⟩ | ⟨-, hd⟩
  swap
  · rw [hd] at hne; simp at hne
  set r := richRun ctx a ctx.N (reps ctx ω) with hr
  have hinv := richRun_invariant ctx a ctx.N (reps ctx ω)
  have hdisj : Disjoint B r.T_ext := Finset.disjoint_right.mpr fun x hx => by
    have h := (Finset.mem_sdiff.mp (hinv.hT_sub hx)).2
    rwa [hbox.B_eq] at h
  have hTr : Q.T_ext B = r.T_ext := by
    rw [hT, hd]
    change group r \ B = _
    rw [hgr]; exact Finset.union_sdiff_cancel_left hdisj
  have hgT : group r = B ∪ Q.T_ext B := by rw [hTr]; exact hgr
  have hinV : ∀ v ∈ B ∪ Q.T_ext B, v ∈ V := fun v hv =>
    (Q.install v).2 ⟨B, hB, Finset.mem_union.1 hv⟩
  refine ⟨ctx.D.inp, extChange r E, coreChange r E,
    { t_eq := hbox.t_eq
      B_eq := hbox.B_eq
      A0_eq := by rw [hbox.A0_eq, hbox.Q_eq]
      change := fun i hi j hj => ?_
      success := by rw [hTr]; exact hsucc }⟩
  rw [hTr] at hi hj
  have hi' : i ∈ survivors r := hi
  have hj' : j ∈ survivors r := hj
  rw [extChange_add_coreChange r E hi' hj', hEE, ← hbox.Q_eq]
  have hpost : cutExt ctx.D.inp.Q
      (applySimultaneousCommit ((pre ω s).nextState E) P.σ (fullOmegaTrueSign ω) V F).storedDiag E =
      cutExt ctx.D.inp.Q (ctx.ySharpOf r.yCur) E := by
    refine cutExt_congr fun x hx => ?_
    by_cases hxg : x ∈ group r
    · rw [hv1 x hxg]
      have hxV : x ∈ V := hinV x (hgT ▸ hxg)
      unfold GlobalStageState.storedDiag
      simp only [applySimultaneousCommit, hxV, ↓reduceIte]
    · have hxV : x ∉ V := fun h => hxg (by
        rw [hgT]; exact installed_in_box Q ht hent hmet hB h (hbox.Q_eq ▸ hx))
      rw [commit_storedDiag ((pre ω s).nextState E) P.σ (fullOmegaTrueSign ω) V F hxV, hv2 x hx hxg]
  have hent' : cutExt ctx.D.inp.Q ((pre ω s).nextState E).storedDiag E = cutExt ctx.D.inp.Q ctx.D.inp.y0 E :=
    cutExt_congr fun x hx => (hbox.y0_eq x hx).symm
  rw [hpost, hent']
  have hiQ := survivors_sub_Q r hi'
  have hjQ := survivors_sub_Q r hj'
  unfold cutExt
  rw [dite_eq_left ⟨hiQ, hjQ⟩, dite_eq_left ⟨hiQ, hjQ⟩]
  rfl

/-- **`CommitRows` along the run**, for the installed set `runV` and the failed set `runF`. -/
theorem commitRows_of_run (hrep : PostSweepReplay P H PrivCoord PrivVal privSite pre node) {B0 : ℕ}
    {C : ℝ} (hok : ∀ s : Fin H.m, s.val + 1 ≤ H.J_clear → HeatEntryClockOK P (H.clock (s.val + 1)))
    {s : Fin H.m} {ω : FullOmega H.L H.m PrivCoord PrivVal} {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hF : E ∉ (pre ω s).stageCuts) (hlam : H.lam ≤ (heatConstsOf P B0).lamStar)
    (hsmall : H.clock 0 ≤ (heatConstsOf P B0).tStar) (hC : 0 ≤ C) (hJ : s.val + 1 ≤ H.J_clear)
    (hU : ∀ y, E ∉ node ω s y) {leaf : Torus3D H.L → Prop}
    (hleaf : ∀ B ∈ eligibleSmallComponents ((pre ω s).nextState E)
        (clearingRConn ((pre ω s).nextState E).t),
      (runDec pre node B0 C ω s E (compAnchor B)).V = ∅ →
      ∃ b ∈ B, ∃ y, (torusL1Dist H.L b y : ℝ) ≤ ((pre ω s).nextState E).t ^ (-(8 : ℝ)) ∧ leaf y)
    (hS : RowSmall P ((pre ω s).nextState E).t) (hT : RowTail P ((pre ω s).nextState E).t)
    (hL : 4 * (Nat.ceil (2 * (P.C_met * ((pre ω s).nextState E).t ^ (-(103 / 100 : ℝ)))) + 2) + 2 <
      H.L)
    (hmet : ∀ x y : Torus3D H.L,
      (torusL1Dist H.L x y : ℝ) / 2 -
          P.C_met * ((pre ω s).nextState E).t ^ (-(103 / 100 : ℝ)) ≤
        collapsedDist H.L (applySimultaneousCommit ((pre ω s).nextState E) P.σ (fullOmegaTrueSign ω)
          (runV pre node B0 C ω s E) (runF pre node B0 C ω s E)).terminalSet x y) :
    Nonempty (CommitRows P H (fullOmegaTrueSign ω) ((pre ω s).nextState E)
      (runV pre node B0 C ω s E) (runF pre node B0 C ω s E) leaf (cOut P C)) := by
  classical
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  let Q := clearingRule hrep hok hE hF hU hleaf
  have hmet0 : ∀ x y : Torus3D H.L,
      (torusL1Dist H.L x y : ℝ) / 2 -
          P.C_met * ((pre ω s).nextState E).t ^ (-(103 / 100 : ℝ)) ≤
        collapsedDist H.L ((pre ω s).nextState E).terminalSet x y := fun x y =>
    (hmet x y).trans (collapsedDist_mono_subset hL3
      (by rw [applySimultaneousCommit_terminalSet]; exact Finset.subset_union_left) x y)
  have h := fun B (hB : B ∈ Q.Succ) => groupHeat_of_run hrep hok hE hF hlam hsmall hC hJ hU Q
    (fun B hB => ⟨(Finset.mem_filter.mp hB).2, rfl⟩) hmet0 hB
  choose inp ΔG DG hh using h
  exact ⟨{
    leg := ((pre ω s).legal_next E hE hF).2
    small := hS
    tail := hT
    size := hL
    rule := Q
    met := hmet
    C_out_nn := by
      have : 0 ≤ 2 * (5 / 4 * C) + 8 := by linarith
      exact this.trans (le_max_left _ _)
    inp := fun B => if hB : B ∈ Q.Succ then inp B hB else trivialBox H.L H.κ
    ΔG := fun B => if hB : B ∈ Q.Succ then ΔG B hB else 0
    DG := fun B => if hB : B ∈ Q.Succ then DG B hB else 0
    heat := fun B hB => by
      simp only [hB, ↓reduceDIte]; exact hh B hB }⟩

end

end Anderson3D.GapCRow
