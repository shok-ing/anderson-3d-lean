import Anderson3D.PrefixRuleStep
import Anderson3D.GapLocSweep
import Anderson3D.GapALegalFormEnd

/-!
# The tests and the decision for two translated tiles

* `locInit_shift`, `run_shift`: the entering state and every state of the stored trial.
* `ports_shift`: the port records `recJ` and `rawL` are equal in the charts by site and kind.
* `trialBound_shift`: the tests of the two trials have the same answer, for all thresholds.
* `pickSeed_shift`: the first admissible retry seed is the same.
* `tileRes_shift`: equal decisions and translated written records, if the records agree on the box.

The numbering of the ports does not matter (`PrefixGreenPorts`); the order of the retry seeds is lexicographic.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixRule

open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapLoc
  Anderson3D.PrefixGreen Anderson3D.GapA.Exec AndersonTools
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

set_option linter.unusedSectionVars false

variable {P : ScaleParams} {H : HorizonConfig P} {s l l' : ℕ}
variable {d : Torus3D H.L} {T : TileConfig P H s l} {T' : TileConfig P H s l'}

/-! ## The entering state -/

section Init

variable {B B' : Finset (Torus3D H.L)} {rec rec' : Torus3D H.L → SiteData} {mass mass' : Torus3D H.L → ℝ}
  {sgn sgn' : Torus3D H.L → Bool}

lemma locState_shift (hB : Sh d B B') (hr : ShF d rec rec') (t t0 E : ℝ) :
    ShF d (locState B s t t0 E rec).site (locState B' s t t0 E rec').site := fun x => by
  unfold locState
  dsimp only
  rw [hr x]; exact if_congr (hB x) rfl rfl

lemma trimBox_shift (hB : Sh d B B') {g g' : GlobalStageState H.L} (hg : ShF d g.site g'.site) :
    Sh d (trimBox B g) (trimBox B' g') := by
  unfold trimBox
  refine hB.filter fun x => ?_
  have hT := (terminal_shift hg).inter hB
  constructor
  · intro h w hw v hv
    have h1 := h (w + d) (by rw [collapsed_shift hT]; exact hw) (v + d) (by rw [l1_shift]; exact hv)
    exact (hB v).1 h1
  · intro h w hw v hv
    obtain ⟨w, rfl⟩ := exists_shift d w
    obtain ⟨v, rfl⟩ := exists_shift d v
    rw [collapsed_shift hT] at hw
    rw [l1_shift] at hv
    exact (hB v).2 (h w hw v hv)

lemma mixedOp_shift {g g' : GlobalStageState H.L} (hg : ShF d g.site g'.site) (hE : g'.E = g.E)
    (hm : ShF d mass mass') (t : ℝ) : ShM d (mixedOp t g mass) (mixedOp t g' mass') := fun x y => by
  have h1 : mixedDiag t g' mass' (x + d) = mixedDiag t g mass x := by
    unfold mixedDiag; rw [hg x, hm x]
  unfold mixedOp
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.one_apply, add_left_inj, adj_shift, h1, hE]

lemma boxRes_shift (hB : Sh d B B') {g g' : GlobalStageState H.L} (hg : ShF d g.site g'.site) (hE : g'.E = g.E)
    (hm : ShF d mass mass') (t : ℝ) : ShM d (boxRes B t g mass) (boxRes B' t g' mass') := fun x y => by
  have hS := trimBox_shift hB hg
  unfold boxRes
  by_cases h : x ∈ trimBox B g ∧ y ∈ trimBox B g
  · rw [dite_eq_left h, dite_eq_left (And.intro ((hS x).2 h.1) ((hS y).2 h.2))]
    exact inv_shift hS (fun a b => mixedOp_shift hg hE hm t a.1 b.1) ⟨x, h.1⟩ ⟨y, h.2⟩
  · rw [dite_eq_right h, dite_eq_right (mt (And.imp (hS x).1 (hS y).1) h)]

lemma guard_shift (hT : CfgM d T T') {g g' : GlobalStageState H.L} (hg : ShF d g.site g'.site) :
    Sh d (T.guardSet g) (T'.guardSet g') := by
  unfold TileConfig.guardSet
  refine (active_shift hg).filter fun x => (pending_shift hg).exists_iff fun p => ?_
  rw [linf_shift, hT.cap]; rfl

lemma preconvSet_shift (hT : CfgM d T T') {g g' : GlobalStageState H.L} (hg : ShF d g.site g'.site) :
    Sh d (T.preconvSet g) (T'.preconvSet g') := by
  unfold TileConfig.preconvSet
  rw [hT.aux]
  split_ifs
  · exact hT.tile.inter (active_shift hg)
  · exact hT.tile.inter ((pending_shift hg).union (guard_shift hT hg))

theorem locInit_shift (hT : CfgM d T T') (hB : Sh d B B') (hr : ShF d rec rec') (hm : ShF d mass mass')
    (hσ : ShF d sgn sgn') (E : ℝ) : StM d (locInit T B E rec mass sgn) (locInit T' B' E rec' mass' sgn') := by
  have hg := locState_shift (s := s) hB hr (H.clock s) (H.clock 0) E
  set g := locState B s (H.clock s) (H.clock 0) E rec with hgd
  set g' := locState B' s (H.clock s) (H.clock 0) E rec' with hgd'
  have hm1 : ShF d (fun i => if i ∈ B then mass i else 0) (fun i => if i ∈ B' then mass' i else 0) :=
    ShF.ite (g := fun _ => (0 : ℝ)) (g' := fun _ => (0 : ℝ)) hm (fun _ => rfl) hB
  have hσ1 : ShF d (fun i => if i ∈ B then sgn i else false) (fun i => if i ∈ B' then sgn' i else false) :=
    ShF.ite (g := fun _ => false) (g' := fun _ => false) hσ (fun _ => rfl) hB
  set m := fun i => if i ∈ B then mass i else 0 with hmd
  set m' := fun i => if i ∈ B' then mass' i else 0 with hmd'
  have hc : ShF d (preconvertStateM T.t g m (T.preconvSet g)).site
      (preconvertStateM T'.t g' m' (T'.preconvSet g')).site :=
    ShF.ite (f := fun i => preconvertSite (m i * T.t) (g.site i)) (f' := fun i => preconvertSite (m' i * T'.t) (g'.site i))
      (fun x => by dsimp only; rw [hg x, hm1 x]; rfl) hg (preconvSet_shift hT hg)
  set c := preconvertStateM T.t g m (T.preconvSet g) with hcd
  set c' := preconvertStateM T'.t g' m' (T'.preconvSet g') with hcd'
  have hp : ShF d (fun i => if i ∈ c.activeSet then m i else 0) (fun i => if i ∈ c'.activeSet then m' i else 0) :=
    ShF.ite (g := fun _ => (0 : ℝ)) (g' := fun _ => (0 : ℝ)) hm1 (fun _ => rfl) (active_shift hc)
  exact {
    idx := rfl
    rem := hT.slots
    E := rfl
    site := hc
    mass := hp
    sqrtA := fun x => by
      change cSqrt (if (c'.site (x + d)).kind = .coupled then Replay.A_coupled (c'.site (x + d)).a
        ((if x + d ∈ c'.activeSet then m' (x + d) else 0) * T'.t) (c'.site (x + d)).rExact
        else ((c'.site (x + d)).ℓ : ℂ)) = _
      have := hp x
      dsimp only at this
      rw [this, hc x]; rfl
    sgn := hσ1
    edited := sh_empty d
    shift := fun _ => rfl
    G := boxRes_shift hB hc rfl hp T.t
    marks := sh_empty d
    alarm := rfl
    stop := rfl
    W := fun _ _ => rfl
    U := fun _ => rfl
    H4 := fun _ => rfl
    S := fun _ => rfl
    pU := fun _ _ => rfl
    pW := fun _ _ => rfl }

variable {ω : TileOmega P H T} {ω' : TileOmega P H T'}

theorem run_shift (hT : CfgM d T T') (hω : SeedM d ω ω') (hB : Sh d B B') (hr : ShF d rec rec') (hm : ShF d mass mass')
    (hσ : ShF d sgn sgn') (E A : ℝ) : ∀ n,
    StM d (locRun T B E rec mass sgn A n ω) (locRun T' B' E rec' mass' sgn' A n ω')
  | 0 => locInit_shift hT hB hr hm hσ E
  | n + 1 => step_shift A hT hω (run_shift hT hω hB hr hm hσ E A n)

end Init

/-! ## The port records -/

section Ports

/-- Ports by site and kind. -/
abbrev SitePort (T : TileConfig P H s l) : Type := {x // x ∈ T.Q_0} × Bool

/-- The chart of the ports by site and kind. -/
def portChart (T : TileConfig P H s l) : SitePort T ≃ PortIdx T :=
  (Equiv.prodComm _ _).trans ((Equiv.boolProdEquivSum _).trans
    ((Equiv.sumCongr T.Q_0.equivFin T.Q_0.equivFin).trans finSumFinEquiv))

lemma portChart_symm (x : {x // x ∈ T.Q_0}) (β : Bool) : finSumFinEquiv.symm (portChart T (x, β)) =
    if β then Sum.inr (T.Q_0.equivFin x) else Sum.inl (T.Q_0.equivFin x) := by
  unfold portChart
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases β <;> rfl

lemma portChart_site (a : SitePort T) : portSite T (portChart T a) = a.1.1 := by
  obtain ⟨x, β⟩ := a
  unfold portSite
  rw [portChart_symm]
  cases β <;> simp

lemma portChart_bit (a : SitePort T) : portIsBit T (portChart T a) = a.2 := by
  obtain ⟨x, β⟩ := a
  unfold portIsBit
  rw [portChart_symm]
  cases β <;> simp

/-- The chart of the translated tile by the ports of the first tile. -/
def portChart' (hT : CfgM d T T') : SitePort T ≃ PortIdx T' :=
  (Equiv.prodCongr hT.q0.equiv (Equiv.refl Bool)).trans (portChart T')

lemma portChart'_site (hT : CfgM d T T') (a : SitePort T) : portSite T' (portChart' hT a) = a.1.1 + d :=
  portChart_site (T := T') (hT.q0.equiv a.1, a.2)

lemma portChart'_bit (hT : CfgM d T T') (a : SitePort T) : portIsBit T' (portChart' hT a) = a.2 :=
  portChart_bit (T := T') (hT.q0.equiv a.1, a.2)

variable {st st₁ : TileExecState P H T} {st' st₁' : TileExecState P H T'}

lemma mem_rem_shift (h : StM d st st') (x : Torus3D H.L) : x + d ∈ st'.remSlots ↔ x ∈ st.remSlots := by
  rw [h.rem, List.mem_map]
  exact ⟨fun ⟨z, hz, hzy⟩ => add_right_cancel (show z + d = x + d from hzy) ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩

lemma massAt_shift (h : StM d st st') (x : Torus3D H.L) (β : Bool) : massAt st' (x + d) β = massAt st x β := by
  unfold massAt
  rw [h.mass x]
  exact if_congr (not_congr (active_shift h.site x)) rfl (if_congr (mem_rem_shift h x) rfl rfl)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {site : ι → Torus3D H.L} {bit : ι → Bool}

lemma tAt_shift (h : StM d st st') : tAt (fun a => site a + d) bit st' = tAt site bit st := by
  ext a b
  unfold tAt TrialUpdates.portT
  simp only [massAt_shift h, physH_shift h (site a) (site b)]

lemma pAt_shift (h : StM d st st') : pAt (fun a => site a + d) bit st' = pAt site bit st := by
  funext a
  unfold pAt TrialUpdates.portP
  dsimp only
  rw [massAt_shift h, siteA_shift h, h.site]

lemma wAt_shift (h : StM d st st') : wAt (fun a => site a + d) bit st' = wAt site bit st := by
  funext a b
  unfold wAt
  rw [pAt_shift h, tAt_shift h]

lemma alive_shift (h : StM d st st') (V : Finset ι) (a b : ι) :
    alive (fun a => site a + d) bit st' V a b ↔ alive site bit st V a b := by
  unfold alive
  rw [massAt_shift h, massAt_shift h]

lemma jInc_shift (h : StM d st st') (h₁ : StM d st₁ st₁') (V : Finset ι) :
    jInc (fun a => site a + d) bit st' st₁' V = jInc site bit st st₁ V := by
  funext a b
  unfold jInc
  rw [tAt_shift h, tAt_shift h₁]
  by_cases hV : alive site bit st₁ V a b
  · rw [ite_eq_left hV, ite_eq_left ((alive_shift h₁ V a b).2 hV)]
  · rw [ite_eq_right hV, ite_eq_right (mt (alive_shift h₁ V a b).1 hV)]

lemma lapInc_shift (h : StM d st st') (h₁ : StM d st₁ st₁') (V : Finset ι) :
    lapInc (fun a => site a + d) bit st' st₁' V = lapInc site bit st st₁ V := by
  funext a b
  unfold lapInc
  rw [wAt_shift h, wAt_shift h₁]
  by_cases hV : alive site bit st₁ V a b
  · rw [ite_eq_left hV, ite_eq_left ((alive_shift h₁ V a b).2 hV)]
  · rw [ite_eq_right hV, ite_eq_right (mt (alive_shift h₁ V a b).1 hV)]

/-- Translated deletions. -/
def DelM (d : Torus3D H.L) : Option (Torus3D H.L → Bool → Bool) → Option (Torus3D H.L → Bool → Bool) → Prop
  | none, none => True
  | some D, some D' => ∀ x β, D' (x + d) β = D x β
  | _, _ => False

theorem stepDel_shift {ω : TileOmega P H T} {ω' : TileOmega P H T'} (hT : CfgM d T T') (hω : SeedM d ω ω')
    (h : StM d st st') : DelM d (stepDel T ω st) (stepDel T' ω' st') := by
  have hn := hT.num
  unfold stepDel
  by_cases hk : st.stepIdx < T.numSlots
  swap
  · have hk' : ¬ st'.stepIdx < T'.numSlots := by rw [h.idx, hn]; exact hk
    rw [dite_eq_right hk, dite_eq_right hk']; trivial
  have hk' : st'.stepIdx < T'.numSlots := by rw [h.idx, hn]; exact hk
  rw [dite_eq_left hk, dite_eq_left hk']
  by_cases h1 : st.stopped = true
  · have h1' : st'.stopped = true := by rw [h.stop]; exact h1
    rw [ite_eq_left h1, ite_eq_left h1']; trivial
  have h1' : ¬ st'.stopped = true := by rw [h.stop]; exact h1
  rw [ite_eq_right h1, ite_eq_right h1']
  dsimp only
  have hc : (omegaLehmer T' ω' ⟨st'.stepIdx, hk'⟩).val = (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val :=
    lehmer_shift hω h.idx
  have hlen : st'.remSlots.length = st.remSlots.length := by rw [h.rem, List.length_map]
  by_cases h2 : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
  swap
  · have h2' : ¬ (omegaLehmer T' ω' ⟨st'.stepIdx, hk'⟩).val < st'.remSlots.length := by rw [hc, hlen]; exact h2
    rw [dite_eq_right h2, dite_eq_right h2']; trivial
  have h2' : (omegaLehmer T' ω' ⟨st'.stepIdx, hk'⟩).val < st'.remSlots.length := by rw [hc, hlen]; exact h2
  rw [dite_eq_left h2, dite_eq_left h2']
  have hx : st'.remSlots[(omegaLehmer T' ω' ⟨st'.stepIdx, hk'⟩).val]'h2' =
      st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'h2 + d := by
    simp only [hc, h.rem, List.getElem_map]
  generalize st'.remSlots[(omegaLehmer T' ω' ⟨st'.stepIdx, hk'⟩).val]'h2' = x' at hx ⊢
  generalize st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'h2 = x at hx ⊢
  subst hx
  have hslot : DelM d (some fun i β => decide (i = x ∧ β = true)) (some fun i β => decide (i = x + d ∧ β = true)) :=
    fun y β => decide_eq_decide.2 (and_congr (add_left_inj d) Iff.rfl)
  by_cases h3 : (st.curSt.site x).kind = .terminal
  · have h3' : (st'.curSt.site (x + d)).kind = .terminal := by rw [h.site]; exact h3
    rw [ite_eq_left h3, ite_eq_left h3']; trivial
  have h3' : ¬ (st'.curSt.site (x + d)).kind = .terminal := by rw [h.site]; exact h3
  rw [ite_eq_right h3, ite_eq_right h3']
  by_cases h4 : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
  · have h4' : (st'.curSt.site (x + d)).kind = .auxiliary ∨ T'.allAux = true := by rw [h.site, hT.aux]; exact h4
    rw [ite_eq_left h4, ite_eq_left h4']; exact hslot
  have h4' : ¬ ((st'.curSt.site (x + d)).kind = .auxiliary ∨ T'.allAux = true) := by rw [h.site, hT.aux]; exact h4
  rw [ite_eq_right h4, ite_eq_right h4']
  have hflip := nextFlip_shift hT hω x
  by_cases h5 : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
  · have h5' : T'.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T' ω' (x + d) = true := by rw [hflip]; exact h5
    rw [ite_eq_left h5, ite_eq_left h5']
    have hfin := finalSign_shift hT hω h.sgn
    have hcs : Casc d (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) x) (bfsCascade T'.B_cap T'.R0
        (st'.curSt.activeSet \ st'.curSt.pendingSet) st'.savedSign (omegaFinalSign T' st'.savedSign ω') (x + d)) := by
      rw [hT.cap]
      exact cascade_shift T.B_cap T.R0 ((active_shift h.site).sdiff (pending_shift h.site)) h.sgn (fun y _ => hfin y) x
    generalize bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
      (omegaFinalSign T st.savedSign ω) x = c at hcs ⊢
    generalize bfsCascade T'.B_cap T'.R0 (st'.curSt.activeSet \ st'.curSt.pendingSet) st'.savedSign
      (omegaFinalSign T' st'.savedSign ω') (x + d) = c' at hcs ⊢
    by_cases h6 : c.aborted = true
    · have h6' : c'.aborted = true := by rw [hcs.aborted]; exact h6
      rw [ite_eq_left h6, ite_eq_left h6']; trivial
    · have h6' : ¬ c'.aborted = true := by rw [hcs.aborted]; exact h6
      rw [ite_eq_right h6, ite_eq_right h6']
      exact fun y β => decide_eq_decide.2 (by rw [massAt_shift h, hcs.queried y])
  · have h5' : ¬ (T'.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T' ω' (x + d) = true) := by rw [hflip]; exact h5
    rw [ite_eq_right h5, ite_eq_right h5']; exact hslot

/-- Equal port records in the charts. -/
structure PrtM (hT : CfgM d T T') (st : TileExecState P H T) (st' : TileExecState P H T') : Prop where
  J : st'.recJ.submatrix (portChart' hT) (portChart' hT) = st.recJ.submatrix (portChart T) (portChart T)
  R : (GapAL.rawL T' st').submatrix (portChart' hT) (portChart' hT) =
    (GapAL.rawL T st).submatrix (portChart T) (portChart T)

lemma chart_shift (h : StM d st st') (h₁ : StM d st₁ st₁') {o o' : Option (Torus3D H.L → Bool → Bool)}
    (ho : DelM d o o') : chartJ (fun a => site a + d) bit st' st₁' o' = chartJ site bit st st₁ o ∧
      chartR (fun a => site a + d) bit st' st₁' o' = chartR site bit st st₁ o := by
  cases o with
  | none => cases o' with
    | none => exact ⟨rfl, rfl⟩
    | some D' => exact ho.elim
  | some D => cases o' with
    | none => exact ho.elim
    | some D' =>
      have hV : (Finset.univ.filter fun a => D' (site a + d) (bit a) = true) =
          Finset.univ.filter fun a => D (site a) (bit a) = true :=
        Finset.filter_congr fun a _ => by rw [show D' (site a + d) (bit a) = D (site a) (bit a) from ho _ _]
      unfold chartJ chartR
      dsimp only
      rw [hV, jInc_shift h h₁, lapInc_shift h h₁]
      exact ⟨rfl, rfl⟩

theorem ports_shift {ω : TileOmega P H T} {ω' : TileOmega P H T'} (hT : CfgM d T T') (hω : SeedM d ω ω')
    {B B' : Finset (Torus3D H.L)} {rec rec' : Torus3D H.L → SiteData} {mass mass' : Torus3D H.L → ℝ}
    {sgn sgn' : Torus3D H.L → Bool} (E A : ℝ)
    (h : ∀ n, StM d (locRun T B E rec mass sgn A n ω) (locRun T' B' E rec' mass' sgn' A n ω')) :
    ∀ n, PrtM hT (locRun T B E rec mass sgn A n ω) (locRun T' B' E rec' mass' sgn' A n ω')
  | 0 => by
    have h0 : ∀ {l : ℕ} (T : TileConfig P H s l) (st : TileExecState P H T), st.recL = 0 → GapAL.rawL T st = 0 :=
      fun T st h => by unfold GapAL.rawL; dsimp only; rw [h, Matrix.mul_zero, Matrix.zero_mul]
    exact ⟨rfl, by rw [h0 T _ rfl, h0 T' _ rfl]; rfl⟩
  | n + 1 => by
    have ih := ports_shift hT hω E A h n
    obtain ⟨a1, a2⟩ := step_chart (portChart T) (site := fun a => a.1.1) (bit := fun a => a.2) portChart_site
      portChart_bit A ω (locRun T B E rec mass sgn A n ω)
    obtain ⟨b1, b2⟩ := step_chart (portChart' hT) (site := fun a => a.1.1 + d) (bit := fun a => a.2)
      (portChart'_site hT) (portChart'_bit hT) A ω' (locRun T' B' E rec' mass' sgn' A n ω')
    obtain ⟨c1, c2⟩ := chart_shift (site := fun a : SitePort T => a.1.1) (bit := fun a => a.2) (h n) (h (n + 1))
      (stepDel_shift hT hω (h n))
    exact ⟨b1.trans ((congrArg₂ (· + ·) ih.J c1).trans a1.symm), b2.trans ((congrArg₂ (· + ·) ih.R c2).trans a2.symm)⟩

end Ports

/-! ## The tests -/

section Tests

variable {st st₀ : TileExecState P H T} {st' st₀' : TileExecState P H T'}

lemma portGram_shift {Q Q' : Finset (Torus3D H.L)} (hQ : Sh d Q Q') (t0 t : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (site : ι → Torus3D H.L) : portGram Q' t0 t (fun a => site a + d) = portGram Q t0 t site := by
  have h1 : (siteGram Q' t0 t).submatrix hQ.equiv hQ.equiv = siteGram Q t0 t := by
    have h := graphLaplacian_chart hQ.equiv
      (fun x y : {x // x ∈ Q'} => if ResetGeom.torusAdj H.L x.1 y.1 then (t0 * t)⁻¹ else 0)
    have h2 : (fun a b : {x // x ∈ Q} => if ResetGeom.torusAdj H.L (hQ.equiv a).1 (hQ.equiv b).1 then (t0 * t)⁻¹
        else 0) = fun a b => if ResetGeom.torusAdj H.L a.1 b.1 then (t0 * t)⁻¹ else 0 := by
      funext a b
      exact if_congr (by rw [hQ.equiv_val, hQ.equiv_val, torusAdj_shift]) rfl rfl
    rw [h2] at h
    unfold siteGram
    rw [← h]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      hQ.equiv.injective.eq_iff]
  have h2 : (portInc Q' fun a => site a + d).submatrix id hQ.equiv = portInc Q site := by
    ext a x
    simp only [portInc, Matrix.submatrix_apply, Matrix.of_apply, id, hQ.equiv_val, add_left_inj]
  unfold portGram
  rw [← h1, Matrix.inv_submatrix_equiv, ← h2, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

lemma norm_shift (hT : CfgM d T T') (h : PrtM hT st st') :
    ‖st'.recJ‖ = ‖st.recJ‖ ∧ ‖st'.recL‖ = ‖st.recL‖ ∧ ‖GapAL.recLN T' st'‖ = ‖GapAL.recLN T st‖ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_recJ_chart st' (portChart' hT), norm_recJ_chart st (portChart T), h.J]
  · rw [norm_recL_chart st' (portChart' hT) (portChart'_site hT), norm_recL_chart st (portChart T) portChart_site, h.R,
      portGram_shift hT.q0]; rfl
  · rw [norm_recLN_chart st' (portChart' hT) (portChart'_site hT), norm_recLN_chart st (portChart T) portChart_site, h.R]
    have : ∀ b : ℝ, capS (fun a : SitePort T => a.1.1 + d) b = capS (fun a : SitePort T => a.1.1) b := fun b => by
      unfold capS; simp only [add_sub_add_right_eq_sub]
    rw [this]; rfl

lemma recBound_shift (hT : CfgM d T T') (h : StM d st st') (hp : PrtM hT st st') {A cT cS cP : ℝ}
    {K K' : Finset (Torus3D H.L)} (hK : Sh d K K') : RecBound T' A cT cS cP K' st' ↔ RecBound T A cT cS cP K st := by
  have hr : T'.rExp = T.rExp := congrArg (StageState.colorDefectExp P) hT.col
  obtain ⟨n1, n2, -⟩ := norm_shift hT hp
  have e1 : (∀ i ∈ T'.Q_test, ∀ j ∈ T'.Q_test, ‖st'.recW i j‖ ≤ cT * T'.t ^ Freedman.sPar) ↔
      ∀ i ∈ T.Q_test, ∀ j ∈ T.Q_test, ‖st.recW i j‖ ≤ cT * T.t ^ Freedman.sPar :=
    hT.test.forall_iff fun x => hT.test.forall_iff fun y => by rw [h.W x y]; rfl
  have e2 : (∀ i ∈ T'.Q_test, ‖st'.recU i‖ ≤ cT * T'.t ^ Freedman.sPar) ↔
      ∀ i ∈ T.Q_test, ‖st.recU i‖ ≤ cT * T.t ^ Freedman.sPar :=
    hT.test.forall_iff fun x => by rw [h.U x]; rfl
  have e3 : (∀ i ∈ T'.Q_test, |st'.recH i| ≤ cT * T'.Hscale * T'.t ^ (Freedman.kPar / 4)) ↔
      ∀ i ∈ T.Q_test, |st.recH i| ≤ cT * T.Hscale * T.t ^ (Freedman.kPar / 4) :=
    hT.test.forall_iff fun x => by rw [h.H4 x]; rfl
  have e4 : (∀ i ∈ T'.Q_test, st'.recS i ≤ cS * T'.t ^ (T'.rExp - P.d_col)) ↔
      ∀ i ∈ T.Q_test, st.recS i ≤ cS * T.t ^ (T.rExp - P.d_col) :=
    hT.test.forall_iff fun x => by rw [h.S x, hr]; rfl
  have e5 : (∀ i ∈ K', ∀ j ∈ K', ‖st'.recPassUnw i j‖ ≤ cP * A) ↔ ∀ i ∈ K, ∀ j ∈ K, ‖st.recPassUnw i j‖ ≤ cP * A :=
    hK.forall_iff fun x => hK.forall_iff fun y => by rw [h.pU x y]
  have e6 : (∀ i ∈ K', ∀ j ∈ K', ‖st'.recPassWtd i j‖ ≤ cP * A) ↔ ∀ i ∈ K, ∀ j ∈ K, ‖st.recPassWtd i j‖ ≤ cP * A :=
    hK.forall_iff fun x => hK.forall_iff fun y => by rw [h.pW x y]
  have e7 : ‖st'.recJ‖ ≤ cT * T'.t ^ (Freedman.aStarPar / 2) ↔ ‖st.recJ‖ ≤ cT * T.t ^ (Freedman.aStarPar / 2) := by
    rw [n1]; rfl
  have e8 : ‖st'.recL‖ ≤ cT * T'.t ^ (Freedman.aStarPar / 2) ↔ ‖st.recL‖ ≤ cT * T.t ^ (Freedman.aStarPar / 2) := by
    rw [n2]; rfl
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨e1.1 h1, e2.1 h2, e3.1 h3, e4.1 h4, e7.1 h5, e8.1 h6, e5.1 h7, e6.1 h8⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨e1.2 h1, e2.2 h2, e3.2 h3, e4.2 h4, e7.2 h5, e8.2 h6, e5.2 h7, e6.2 h8⟩

lemma divisor_shift (h₀ : StM d st₀ st₀') (h : StM d st st') :
    (cumDivisor T' st₀' st').submatrix h.edited.equiv h.edited.equiv = cumDivisor T st₀ st := by
  unfold cumDivisor
  rw [Matrix.submatrix_add, Pi.add_apply, Pi.add_apply, Matrix.submatrix_one_equiv,
    ← Matrix.submatrix_mul_equiv _ _ _ h.edited.equiv]
  congr 2
  · ext a b; exact h₀.G a.1 b.1
  · ext a b
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, h.edited.equiv.injective.eq_iff]
    rw [h.edited.equiv_val, h.shift]

lemma opNorm_equiv {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (M : Matrix κ κ ℂ) (C : ℝ) : Traces.OpNormLe (M.submatrix e e) C ↔ Traces.OpNormLe M C := by
  refine ⟨fun h => ?_, fun h => GapALegalForm.opNormLe_submatrix e.injective h⟩
  have := GapALegalForm.opNormLe_submatrix e.symm.injective h
  rwa [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at this

/-- **The tests of two translated trials have the same answer.** -/
theorem trialBound_shift (hT : CfgM d T T') {run : ℕ → TileExecState P H T} {run' : ℕ → TileExecState P H T'}
    (h : ∀ n, StM d (run n) (run' n)) (hp : ∀ n, PrtM hT (run n) (run' n)) (A cT cS cP cD : ℝ) :
    TrialBound T' A cT cS cP cD run' ↔ TrialBound T A cT cS cP cD run := by
  have hn := hT.num
  have hK := hT.k0.inter (active_shift (h 0).site)
  have e1 : (run' T'.numSlots).spatialAlarm = (run T.numSlots).spatialAlarm := by rw [hn]; exact (h _).alarm
  have e2 : ∀ k, RecBound T' A cT cS cP (T'.K_0 ∩ (run' 0).curSt.activeSet) (run' k) ↔
      RecBound T A cT cS cP (T.K_0 ∩ (run 0).curSt.activeSet) (run k) := fun k => recBound_shift hT (h k) (hp k) hK
  have e3 : ∀ k, (cumDivisor T' (run' 0) (run' k)).det = (cumDivisor T (run 0) (run k)).det := fun k => by
    rw [← divisor_shift (h 0) (h k), Matrix.det_submatrix_equiv_self]
  have e4 : ∀ k, Traces.OpNormLe (cumDivisor T' (run' 0) (run' k))⁻¹ (cD * T'.t ^ (-100 : ℝ)) ↔
      Traces.OpNormLe (cumDivisor T (run 0) (run k))⁻¹ (cD * T.t ^ (-100 : ℝ)) := fun k => by
    rw [← divisor_shift (h 0) (h k), Matrix.inv_submatrix_equiv, opNorm_equiv]; rfl
  have e5 : ∀ k, ‖GapAL.recLN T' (run' k)‖ = ‖GapAL.recLN T (run k)‖ := fun k => (norm_shift hT (hp k)).2.2
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [hn] at h2 h3 h4 h5
    exact ⟨e1 ▸ h1, fun k hk => (e2 k).1 (h2 k hk), fun k hk => e3 k ▸ h3 k hk, fun k hk => (e4 k).1 (h4 k hk),
      fun k hk => (e5 k) ▸ h5 k hk⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [← hn] at h2 h3 h4 h5
    exact ⟨e1 ▸ h1, fun k hk => (e2 k).2 (h2 k hk), fun k hk => (e3 k).symm ▸ h3 k hk, fun k hk => (e4 k).2 (h4 k hk),
      fun k hk => (e5 k).symm ▸ h5 k hk⟩

end Tests

end

end Anderson3D.PrefixRule
