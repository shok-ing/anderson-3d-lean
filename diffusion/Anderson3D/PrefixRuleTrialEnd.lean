import Anderson3D.PrefixRuleEntry
import Anderson3D.PrefixResetForm

/-!
# The record which a stored trial writes converges

* `locRun_stored` : along a stored trial the stored value `rStored` equals the running value `rExact`, at every site and every step;
* `sgM_step` : one step changes the sign of a record off the auxiliary sites by a rule which reads only the event of the step;
* `TrialW.stable_sgn` : hence this sign is stable at every step. No gap of `a` is used;
* `TrialW.recOn_run`, **`TrialW.recOn_end`** : the record at a site after `n` steps, and at the end of the trial, has the form `RecOn`.

No test enters: the statements hold for rejected trials too.
-/

namespace Anderson3D.PrefixRule

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapLoc Anderson3D.PrefixTree Anderson3D.PrefixLim
open Anderson3D.GapTrans Anderson3D.GapA.Exec Anderson3D.AugSweep
open AndersonTools

noncomputable section

/-! ## The stored value along a trial -/

section Stored

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {B : Finset (Torus3D H.L)} {E A : ℝ}
  {rec : Torus3D H.L → SiteData} {mass : Torus3D H.L → ℝ} {sgn : Torus3D H.L → Bool}

/-- One step keeps `rStored = rExact`. -/
lemma step_stored (ω : TileOmega P H T) {st : TileExecState P H T} (h : ∀ z, (st.curSt.site z).rStored = (st.curSt.site z).rExact)
    (z : Torus3D H.L) : ((clearStop (stepTileExec T A ω st)).curSt.site z).rStored =
      ((clearStop (stepTileExec T A ω st)).curSt.site z).rExact := by
  change ((stepTileExec T A ω st).curSt.site z).rStored = ((stepTileExec T A ω st).curSt.site z).rExact
  have hite : ∀ (q : Prop) [Decidable q] (u v : SiteData), u.rStored = u.rExact → v.rStored = v.rExact →
      (if q then u else v).rStored = (if q then u else v).rExact := fun q _ u v hu hv => by split_ifs <;> assumption
  unfold stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  swap
  · rw [dite_eq_right hk]; exact h z
  rw [dite_eq_left hk]
  by_cases h1 : st.stopped = true
  · rw [ite_eq_left h1]; exact h z
  rw [ite_eq_right h1]
  dsimp only
  by_cases h2 : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
  swap
  · rw [dite_eq_right h2]; exact h z
  rw [dite_eq_left h2]
  generalize st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'h2 = x
  by_cases h3 : (st.curSt.site x).kind = .terminal
  · rw [ite_eq_left h3]; exact h z
  rw [ite_eq_right h3]
  by_cases h4 : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
  · rw [ite_eq_left h4]
    exact hite (z = x) _ _ (h x) (h z)
  rw [ite_eq_right h4]
  by_cases h5 : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
  · rw [ite_eq_left h5]
    by_cases h6 : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) x).aborted = true
    · rw [ite_eq_left h6]; exact h z
    · rw [ite_eq_right h6]
      exact hite (z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) x).queried) _ _ (h z) (h z)
  · rw [ite_eq_right h5]
    refine hite (z = x) _ _ ?_ (h z)
    unfold coupledSlotUpdate
    dsimp only
    rw [h]

/-- The entering state has `rStored = rExact`: a converted slot has mass `1`. -/
lemma init_stored {X : ℝ} (ω : TileOmega P H T) (I : StoredEntry T X A B E rec mass sgn) (z : Torus3D H.L) :
    ((locInit T B E rec mass sgn).curSt.site z).rStored = ((locInit T B E rec mass sgn).curSt.site z).rExact := by
  have e : (locInit T B E rec mass sgn).curSt.site z = if z ∈ T.preconvSet (locState B s (H.clock s) (H.clock 0) E rec) then
        preconvertSite ((if z ∈ B then mass z else 0) * T.t) (if z ∈ B then { rec z with rExact := (rec z).rStored } else voidSite)
      else if z ∈ B then { rec z with rExact := (rec z).rStored } else voidSite := rfl
  by_cases hB : z ∈ B
  swap
  · rw [e, ite_eq_right hB, ite_eq_right hB]
    unfold preconvertSite
    split_ifs <;> simp_all [voidSite]
  by_cases hc : z ∈ T.preconvSet (locState B s (H.clock s) (H.clock 0) E rec)
  swap
  · rw [e, ite_eq_right hc, ite_eq_left hB]
  by_cases hk : (rec z).kind = .coupled
  swap
  · rw [e, ite_eq_left hc, ite_eq_left hB, ite_eq_left hB]
    unfold preconvertSite
    rw [ite_eq_right hk]
  have hka : ((locInit T B E rec mass sgn).curSt.site z).kind = .auxiliary := by
    rw [e, ite_eq_left hc, ite_eq_left hB, ite_eq_left hB]
    unfold preconvertSite
    rw [ite_eq_left hk]
  have hsl : z ∈ T.slotList := by
    have h9 := hc
    unfold TileConfig.preconvSet at h9
    split_ifs at h9 <;> exact List.mem_toFinset.1 (Finset.mem_inter.1 h9).1
  have hm : mass z = 1 := by
    have h9 := entry_mass ω I hB hsl (by rw [hka]; decide)
    have h10 : (locInit T B E rec mass sgn).portMass z =
        if z ∈ (locInit T B E rec mass sgn).curSt.activeSet then (if z ∈ B then mass z else 0) else 0 := rfl
    rw [h10, ite_eq_left (by simp [GlobalStageState.activeSet, hka]), ite_eq_left hB] at h9
    exact h9
  have ht : mass z * T.t ≠ 0 := by rw [hm, one_mul]; exact T.t_pos.ne'
  rw [e, ite_eq_left hc, ite_eq_left hB, ite_eq_left hB]
  exact sub_eq_zero.1 ((preconvert_stored ht _).trans (sub_self _))

/-- **Along a stored trial the stored value is the running value.** -/
theorem locRun_stored {X : ℝ} (ω : TileOmega P H T) (I : StoredEntry T X A B E rec mass sgn) (n : ℕ) (z : Torus3D H.L) :
    ((locRun T B E rec mass sgn A n ω).curSt.site z).rStored = ((locRun T B E rec mass sgn A n ω).curSt.site z).rExact := by
  induction n generalizing z with
  | zero => exact init_stored ω I z
  | succ n ih => exact step_stored ω ih z

end Stored

/-! ## The sign off the auxiliary sites in the model -/

section Model

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The sign of the record at `i`, `false` at an auxiliary site. -/
def sgM (d : MD W) (ρ : MR W) (i : W) : Bool := decide (d.kind i ≠ .auxiliary ∧ 0 < ρ.a i)

/-- The change of the signs by an event. -/
def sgE (s : W → Bool) : Ev W → W → Bool
  | .casc Z _ f => fun i => if i ∈ Z then f i else s i
  | .flip x s' => fun i => if i = x then s' else s i
  | _ => s

/-- The drawn site of an auxiliary step. -/
lemma ev_aux {p : TrD W} {d : MD W} {x : W} {ξ : Bool} (h : (ev p d).1 = .aux x ξ) :
    x ∈ d.rem ∧ d.kind x ≠ .terminal ∧ (d.kind x = .auxiliary ∨ p.allAux = true) := by
  unfold ev at h
  dsimp only at h
  split_ifs at h with h1 h2 h3 h4 h5
  injection h with h6 h7
  subst h6
  exact ⟨List.getElem_mem _, h4, h5⟩

/-- The drawn site of a flip. -/
lemma ev_flip {p : TrD W} {d : MD W} {x : W} {s' : Bool} (h : (ev p d).1 = .flip x s') : d.kind x ≠ .auxiliary := by
  unfold ev at h
  dsimp only at h
  split_ifs at h with h1 h2 h3 h4 h5
  injection h with h6 h7
  subst h6
  exact fun h => h5 (.inl h)

/-- The remaining slots of a step were remaining before. -/
lemma ev_rem (p : TrD W) (d : MD W) : ∀ i ∈ (ev p d).2, i ∈ d.rem := by
  intro i hi
  unfold ev at hi
  dsimp only at hi
  split_ifs at hi <;> first | exact hi | exact List.mem_of_mem_eraseIdx hi

/-- No remaining slot of an all-auxiliary trial is coupled. -/
def NoC (p : TrD W) (d : MD W) : Prop := p.allAux = true → ∀ i ∈ d.rem, d.kind i ≠ .coupled

lemma NoC.step {p : TrD W} {d : MD W} (h : NoC p d) : NoC p (dstep p d) := by
  intro ha i hi
  have h1 : ∀ e : Ev W, (dact p d (ev p d).2 e).rem = (ev p d).2 := fun e => by cases e <;> rfl
  have h2 := h ha i (ev_rem p d i (by rw [← h1 (ev p d).1]; exact hi))
  unfold dstep
  cases (ev p d).1 with
  | casc Z M f =>
    change (if i ∈ Z then SiteKind.terminal else d.kind i) ≠ .coupled
    split_ifs
    · decide
    · exact h2
  | none => exact h2
  | quiet => exact h2
  | aux x ξ => exact h2
  | abort => exact h2
  | flip x s' => exact h2

lemma NoC.run {p : TrD W} {d : MD W} (h : NoC p d) (n : ℕ) : NoC p (drun p d n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.step

/-- **One step changes the sign by a rule which reads only the event.** -/
theorem sgM_step {p : TrD W} {pR : TrR} {d : MD W} {ρ : MR W} (hm : 0 < pR.mag) (hσ : 0 < pR.σ) (h : NoC p d) :
    sgM (dstep p d) (rstep pR d.kind (ev p d).1 ρ) = sgE (sgM d ρ) (ev p d).1 := by
  funext i
  unfold dstep
  generalize he : (ev p d).1 = e
  cases e with
  | none => rfl
  | quiet => rfl
  | abort => rfl
  | aux x ξ =>
    obtain ⟨h1, h2, h3⟩ := ev_aux he
    have h4 : d.kind x = .auxiliary := by
      rcases h3 with h3 | h3
      · exact h3
      · have h5 := h h3 x h1
        cases hk : d.kind x with
        | coupled => exact absurd hk h5
        | auxiliary => rfl
        | terminal => exact absurd hk h2
    change decide (d.kind i ≠ .auxiliary ∧ 0 < if i = x then _ else ρ.a i) = decide (d.kind i ≠ .auxiliary ∧ 0 < ρ.a i)
    by_cases hi : i = x
    · subst hi; simp [h4]
    · rw [ite_eq_right hi]
  | casc Z M f =>
    change decide ((if i ∈ Z then SiteKind.terminal else d.kind i) ≠ .auxiliary ∧
      0 < if i ∈ Z then pR.σ * Anderson3D.signVal (f i) else ρ.a i) = if i ∈ Z then f i else sgM d ρ i
    by_cases hi : i ∈ Z
    · simp only [ite_eq_left hi]
      rw [mul_comm]
      have h1 := decide_signVal (f i) hσ
      simpa using h1
    · simp only [ite_eq_right hi]; rfl
  | flip x s' =>
    have h1 := ev_flip he
    change decide (d.kind i ≠ .auxiliary ∧ 0 < if i = x then Anderson3D.signVal s' * pR.mag else ρ.a i) = if i = x then s' else sgM d ρ i
    by_cases hi : i = x
    · subst hi
      simp only
      have h2 := decide_signVal s' hm
      simpa [h1] using h2
    · simp only [ite_eq_right hi]; rfl

end Model

/-! ## The end record along the limit -/

/-- Case distinction for records. -/
theorem recOn_bind {X S : Type*} [Countable S] {l : ℝ → Filter X} {C : Set ℝ} {d : ℝ → X → S} (h : StableOn l C d)
    {G : S → ℝ → X → SRec} (hG : ∀ s, RecOn l {κ ∈ C | ∀ᶠ x in l κ, d κ x = s} (G s)) : RecOn l C fun κ x => G (d κ x) κ x :=
  ⟨.bind (G := fun s κ x => (G s κ x).site.kind) h fun s => (hG s).kind,
    .bind (G := fun s κ x => (G s κ x).site.pending) h fun s => (hG s).pending,
    .bind (G := fun s κ x => (G s κ x).guard) h fun s => (hG s).guard,
    .bind (G := fun s κ x => sgnR (G s κ x).site) h fun s => (hG s).sign,
    .bind (G := fun s κ x => (G s κ x).site.a) h fun s => (hG s).a,
    .bind (G := fun s κ x => (G s κ x).site.ℓ) h fun s => (hG s).ell,
    .bind (G := fun s κ x => (G s κ x).site.rStored) h fun s => (hG s).rStored,
    .bind (G := fun s κ x => (G s κ x).mass) h fun s => (hG s).mass⟩

section Family

variable {W : Type*} [Fintype W] [DecidableEq W]
variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {s j : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)} {B : ∀ κ x, Finset (Torus3D (H κ x).L)}
  {E A : ℝ → X → ℝ} {rec : ∀ κ x, Torus3D (H κ x).L → SiteData} {mass : ∀ κ x, Torus3D (H κ x).L → ℝ}
  {sgn : ∀ κ x, Torus3D (H κ x).L → Bool} {ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)} {c : ∀ κ x, W ↪ Torus3D (H κ x).L}
  {p : ℝ → X → TrD W} {pR : ℝ → X → TrR} {t₀ : ℝ → ℝ}

/-- State of the trial after `n` steps. -/
local notation "run" => fun n κ x => locRun (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) n (ω κ x)

omit [Fintype W] [DecidableEq W] in
/-- The sign of an entering site: that of its record, if it lies in the box and is not converted. -/
lemma ini_sgn (κ : ℝ) (x : X) (i : W) :
    sgnR ((locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)).curSt.site (c κ x i)) =
      ((code T B E rec c i κ x).1 && !((code T B E rec c i κ x).2.1 && decide ((code T B E rec c i κ x).2.2 = .coupled)) &&
        sgnR (rec κ x (c κ x i))) := by
  rw [loc_site]
  unfold code
  by_cases h1 : c κ x i ∈ B κ x
  · by_cases h2 : c κ x i ∈ (T κ x).preconvSet
      (locState (B κ x) (s κ x) ((H κ x).clock (s κ x)) ((H κ x).clock 0) (E κ x) (rec κ x))
    · by_cases h3 : (rec κ x (c κ x i)).kind = .coupled
      · rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left h1, sgnR_aux (by unfold preconvertSite; rw [ite_eq_left h3])]
        simp [h1, h2, h3]
      · rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left h1]
        unfold preconvertSite
        rw [ite_eq_right h3]
        simp only [h1, h2, h3, decide_true, decide_false, Bool.and_false, Bool.not_false, Bool.true_and]
        rfl
    · rw [ite_eq_right h2, ite_eq_left h1]
      simp only [h1, h2, decide_true, decide_false, Bool.false_and, Bool.not_false, Bool.true_and]
      rfl
  · have h4 : ∀ t : ℝ, sgnR (preconvertSite t voidSite) = false ∧ sgnR voidSite = false := fun t => by
      unfold preconvertSite
      rw [ite_eq_right (by decide)]
      simp [sgnR, voidSite]
    simp only [h1, ite_false, decide_false, Bool.false_and]
    split_ifs
    · exact (h4 _).1
    · exact (h4 1).2

omit [Fintype W] [DecidableEq W] in
/-- The slots of an all-auxiliary trial enter converted. -/
lemma noC_init {κ : ℝ} {x : X} (hp : InWin (T κ x) (ω κ x) (c κ x) (p κ x) (pR κ x)) :
    NoC (p κ x) (pullD (p κ x).late (c κ x) (locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)) (p κ x).slots) := by
  intro ha i hi
  change ((locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)).curSt.site (c κ x i)).kind ≠ .coupled
  have hQ : c κ x i ∈ (T κ x).Q_tile := by
    unfold TileConfig.Q_tile
    rw [List.mem_toFinset, hp.slots]
    exact List.mem_map_of_mem hi
  rw [ini_kind]
  unfold kindC code
  dsimp only
  by_cases h1 : c κ x i ∈ B κ x
  swap
  · rw [ite_eq_right (by simpa using h1)]; decide
  rw [ite_eq_left (decide_eq_true h1)]
  by_cases h3 : (rec κ x (c κ x i)).kind = .coupled
  · have h4 : c κ x i ∈ (T κ x).preconvSet
        (locState (B κ x) (s κ x) ((H κ x).clock (s κ x)) ((H κ x).clock 0) (E κ x) (rec κ x)) := by
      unfold TileConfig.preconvSet
      rw [ite_eq_left (hp.allAux.trans ha), Finset.mem_inter]
      refine ⟨hQ, ?_⟩
      unfold GlobalStageState.activeSet locState
      simp [h1, h3]
    rw [ite_eq_left ⟨decide_eq_true h4, h3⟩]
    exact fun h => SiteKind.noConfusion h
  · rw [ite_eq_right fun h => h3 h.2]; exact h3

variable [∀ κ, NeBot (l κ)]

/-- **The sign off the auxiliary sites is stable at every step.** -/
theorem TrialW.stable_sgn (h : TrialW l C T B E A rec mass sgn ω c p pR t₀)
    (hs : ∀ i, StableOn l C fun κ x => sgnR (rec κ x (c κ x i))) (n : ℕ) :
    StableOn l C fun κ x => sgM (dAt T B E rec mass sgn c p n κ x) (rAt T B E rec mass sgn c p pR n κ x) := by
  induction n with
  | zero =>
    refine StableOn.pi (d := fun i κ x => sgM (dAt T B E rec mass sgn c p 0 κ x) (rAt T B E rec mass sgn c p pR 0 κ x) i) fun i => ?_
    refine ((h.stable_code i).prodMk (hs i)).map
      (fun q : (Bool × Bool × SiteKind) × Bool => q.1.1 && !(q.1.2.1 && decide (q.1.2.2 = .coupled)) && q.2) |>.congr
        fun κ _ => .of_forall fun x => ?_
    exact (ini_sgn (mass := mass) (sgn := sgn) κ x i).symm
  | succ n ih =>
    refine ((h.p.prodMk ((h.sites n).2.1.prodMk ih)).map
      fun q : TrD W × MD W × (W → Bool) => sgE q.2.2 (ev q.1 q.2.1).1).congr fun κ hκ => ?_
    filter_upwards [h.win κ hκ] with x hx
    refine (sgM_step ?_ ?_ ((noC_init hx).run n)).symm
    · rw [← hx.mag]; exact reportMag_pos _ _ (by omega)
    · rw [← hx.σ]; exact (P κ x).hσ0

/-- **The record after `n` steps converges.** -/
theorem TrialW.recOn_run (h : TrialW l C T B E A rec mass sgn ω c p pR t₀)
    (hs : ∀ i, StableOn l C fun κ x => sgnR (rec κ x (c κ x i))) (n : ℕ) (i : W) :
    RecOn l C fun κ x => ⟨eraseExact (((run) n κ x).curSt.site (c κ x i)), ((run) n κ x).portMass (c κ x i), false⟩ := by
  obtain ⟨h1, h2, h3⟩ := h.sites n
  refine ⟨?_, ?_, stableOn_const false, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h2.map fun d => d.kind i).congr fun κ hκ => (h1 κ hκ).mono fun x hx => (hx.kind i).symm
  · exact (h2.map fun d => d.pend i).congr fun κ hκ => (h1 κ hκ).mono fun x hx => (hx.pend i).symm
  · refine ((h.stable_sgn hs n).map fun f => f i).congr fun κ hκ => (h1 κ hκ).mono fun x hx => ?_
    unfold sgM sgnR
    rw [← hx.kind i, ← hx.a i]
    rfl
  · exact (h3.a i).congr fun κ hκ => (h1 κ hκ).mono fun x hx => (hx.a i).symm
  · exact (h3.ℓ i).congr fun κ hκ => (h1 κ hκ).mono fun x hx => (hx.ℓ i).symm
  · refine (h3.r i).congr fun κ hκ => ?_
    filter_upwards [h1 κ hκ, h.entry κ hκ] with x hx hy
    exact (hx.r i).symm.trans (locRun_stored (ω κ x) hy n (c κ x i)).symm
  · exact (h3.m i).congr fun κ hκ => (h1 κ hκ).mono fun x hx => (hx.m i).symm

/-- **The end record of a stored trial converges**, at every site of the window. The trial may be accepted or not. -/
theorem TrialW.recOn_end (h : TrialW l C T B E A rec mass sgn ω c p pR t₀)
    (hs : ∀ i, StableOn l C fun κ x => sgnR (rec κ x (c κ x i))) (i : W) :
    RecOn l C fun κ x => ⟨eraseExact (((run) (T κ x).numSlots κ x).curSt.site (c κ x i)),
      ((run) (T κ x).numSlots κ x).portMass (c κ x i), false⟩ := by
  refine (recOn_bind (h.p.map fun p => p.N) (G := fun n κ x =>
    ⟨eraseExact (((run) n κ x).curSt.site (c κ x i)), ((run) n κ x).portMass (c κ x i), false⟩)
    fun n => (h.recOn_run hs n i).mono fun κ hκ => hκ.1).congr fun κ hκ => (h.win κ hκ).mono fun x hx => ?_
  dsimp only
  rw [← hx.N]

end Family

end

end Anderson3D.PrefixRule
