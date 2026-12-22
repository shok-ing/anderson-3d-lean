import Anderson3D.PrefixRuleTrialDiv

/-!
# The records of a stored trial which are indexed by sites

* `TameRec` : the records `W`, `U`, `H`, `S` and the passive records converge in the chart;
* `TrialX.tame_rec` : they do after `n` steps, while there is no alarm and the divisor tests hold. No other test is used.
-/

namespace Anderson3D.PrefixRule

open Set Filter Topology Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixGreen
open Anderson3D.GapLoc Anderson3D.GapTrans Anderson3D.AugSweep
open AndersonTools

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Terminal sites stay terminal. -/
lemma dstep_kind (p : TrD W) (d : MD W) {i : W} (h : (dstep p d).kind i ≠ .terminal) : d.kind i ≠ .terminal := by
  unfold dstep dact at h
  cases he : (ev p d).1 <;> rw [he] at h <;> dsimp only at h
  case casc Z M f =>
    split_ifs at h with h1
    · exact absurd rfl h
    · exact h
  all_goals exact h

variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {s j : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)} {B : ∀ κ x, Finset (Torus3D (H κ x).L)}
  {E A : ℝ → X → ℝ} {rec : ∀ κ x, Torus3D (H κ x).L → SiteData} {mass : ∀ κ x, Torus3D (H κ x).L → ℝ}
  {sgn : ∀ κ x, Torus3D (H κ x).L → Bool} {ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)} {c : ∀ κ x, W ↪ Torus3D (H κ x).L}
  {p : ℝ → X → TrD W} {pR : ℝ → X → TrR} {t₀ : ℝ → ℝ} {st : ∀ κ x, TileExecState (P κ x) (H κ x) (T κ x)}

/-- **The records indexed by sites converge in the chart.** -/
structure TameRec (l : ℝ → Filter X) (C : Set ℝ) (c : ∀ κ x, W ↪ Torus3D (H κ x).L)
    (st : ∀ κ x, TileExecState (P κ x) (H κ x) (T κ x)) : Prop where
  W : ∀ i k, TameOn l C fun κ x => (st κ x).recW (c κ x i) (c κ x k)
  U : ∀ i, TameOn l C fun κ x => (st κ x).recU (c κ x i)
  Hs : ∀ i, TameOn l C fun κ x => (st κ x).recH (c κ x i)
  S : ∀ i, TameOn l C fun κ x => (st κ x).recS (c κ x i)
  PU : ∀ i k, TameOn l C fun κ x => (st κ x).recPassUnw (c κ x i) (c κ x k)
  PW : ∀ i k, TameOn l C fun κ x => (st κ x).recPassWtd (c κ x i) (c κ x k)

/-- State of the trial after `n` steps. -/
local notation "run" => fun n κ x => locRun (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) n (ω κ x)

omit [Fintype W] [DecidableEq W] in
lemma tame_on {A : Type*} [TopologicalSpace A] [Zero A] {k : ℝ → X → SiteKind} (hk : StableOn l C k) {F : ℝ → X → A} (hF : TameOn l C F) :
    TameOn l C fun κ x => if k κ x ≠ .terminal then F κ x else 0 :=
  TameOn.bind hk (G := fun q κ x => if q ≠ .terminal then F κ x else 0) fun _ => (tame_cond _ hF (.const 0)).mono fun _ hκ => hκ.1

omit [Fintype W] [DecidableEq W] in
/-- **One step of the records.** `ha` : active sites were active before the step. -/
theorem TameRec.step [Finite W] [DecidableEq W] [∀ κ, NeBot (l κ)] {st' : ∀ κ x, TileExecState (P κ x) (H κ x) (T κ x)} (hr : TameRec l C c st)
    (h : TameSite l C c st) (h' : TameSite l C c st') {wt : ℝ → X → W → W → ℝ} (hw : ∀ i k, TameOn l C fun κ x => wt κ x i k)
    (hd : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ i k, torusSpatialWeight (H κ x).L (c κ x i) (c κ x k) = wt κ x i k)
    (hF : ∀ κ ∈ C, ∀ᶠ x in l κ, StepF (T κ x) (st κ x) (st' κ x))
    (ha : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ i, ((st' κ x).curSt.site (c κ x i)).kind ≠ .terminal → ((st κ x).curSt.site (c κ x i)).kind ≠ .terminal) :
    TameRec l C c st' := by
  have := Fintype.ofFinite W
  have hwt : ∀ i k, TameOn l C fun κ x => ((wt κ x i k : ℝ) : ℂ) := fun i k =>
    tame_ofReal (hw i k)
  refine ⟨fun i k => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i k => ?_, fun i k => ?_⟩
  · refine (tame_add (hr.W i k) (tame_on (h'.kind i) (tame_on (h'.kind k)
      (tame_mul (hwt i k) (tame_sub (h'.wMat i k) (h.wMat i k)))))).congr fun κ hκ => ?_
    filter_upwards [hF κ hκ, ha κ hκ, hd κ hκ] with x h1 h2 h3
    rw [h1.W, h3]
    simp only [mem_act]
    by_cases hi : ((st' κ x).curSt.site (c κ x i)).kind ≠ .terminal
    swap
    · rw [ite_eq_right hi, ite_eq_right fun h => hi h.1]
    by_cases hk : ((st' κ x).curSt.site (c κ x k)).kind ≠ .terminal
    swap
    · rw [ite_eq_left hi, ite_eq_right hk, ite_eq_right fun h => hk h.2]
    rw [ite_eq_left hi, ite_eq_left hk, ite_eq_left ⟨hi, hk⟩]
    unfold W0
    simp only [mem_act]
    rw [ite_eq_left ⟨hi, hk⟩, ite_eq_left ⟨h2 i hi, h2 k hk⟩]
  · refine (tame_add (hr.U i) (tame_on (h'.kind i) (tame_sub (h'.U i) (h.U i)))).congr fun κ hκ => ?_
    filter_upwards [hF κ hκ, ha κ hκ] with x h1 h2
    rw [h1.U]
    simp only [mem_act]
    by_cases hi : ((st' κ x).curSt.site (c κ x i)).kind ≠ .terminal
    · rw [ite_eq_left hi, ite_eq_left hi]
      unfold U0
      simp only [mem_act]
      rw [ite_eq_left hi, ite_eq_left (h2 i hi)]
    · rw [ite_eq_right hi, ite_eq_right hi]
  · refine (tame_add (hr.Hs i) (tame_on (h'.kind i) (tame_sub (h'.H4 i) (h.H4 i)))).congr fun κ hκ => ?_
    filter_upwards [hF κ hκ] with x h1
    rw [h1.Hs]
    simp only [mem_act]
  · refine (tame_add (hr.S i) (tame_on (h'.kind i) (tame_sub (h'.S i) (h.S i)))).congr fun κ hκ => ?_
    filter_upwards [hF κ hκ] with x h1
    rw [h1.S]
    simp only [mem_act]
  · refine (tame_add (hr.PU i k) (tame_sub (h'.G i k) (h.G i k))).congr fun κ hκ => ?_
    filter_upwards [hF κ hκ] with x h1
    rw [h1.PU]
  · refine (tame_add (hr.PW i k) (TameOn.bind ((h.kind i).prodMk (h.kind k)) (G := fun q κ x =>
      if q.1 ≠ .terminal ∨ q.2 ≠ .terminal then ((wt κ x i k : ℝ) : ℂ) * ((st' κ x).fullG (c κ x i) (c κ x k) -
        (st κ x).fullG (c κ x i) (c κ x k)) else 0) fun q => (tame_cond _ (tame_mul (hwt i k)
          (tame_sub (h'.G i k) (h.G i k))) (.const 0)).mono fun κ hκ => hκ.1)).congr fun κ hκ => ?_
    filter_upwards [hF κ hκ, hd κ hκ] with x h1 h3
    rw [h1.PW, h3]
    simp only [mem_act]

omit [Fintype W] [DecidableEq W] in
lemma DivGood.pred {n : ℕ} {κ : ℝ} {x : X} (h : DivGood T B E A rec mass sgn ω (n + 1) κ x) : DivGood T B E A rec mass sgn ω n κ x :=
  ⟨n.le_succ.trans h.1, alarm_before (ω κ x) n.le_succ h.2.1, fun i hi => h.2.2 i (hi.trans n.le_succ)⟩

/-- **The records after `n` steps converge**, while the divisor tests hold. -/
theorem TrialX.tame_rec [∀ κ, NeBot (l κ)] (h : TrialX l C T B E A rec mass sgn ω c p pR t₀) (hC : C ⊆ Iic 1) (n : ℕ)
    (hg : ∀ κ ∈ C, ∀ᶠ x in l κ, DivGood T B E A rec mass sgn ω n κ x) : TameRec l C c ((run) n) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ => .const 0, fun _ => .const 0, fun _ => .const 0, fun _ => .const 0, fun _ _ => .const 0, fun _ _ => .const 0⟩
  | succ n ih =>
    have hg' := fun κ hκ => (hg κ hκ).mono fun x hx => hx.pred
    refine (ih hg').step (h.tame_run hC n hg') (h.tame_run hC (n + 1) hg)
      (wt := fun κ x i k => (1 + ((p κ x).dist i k : ℝ)) ^ Freedman.betaPar)
      (fun i k => (h.base.p.map fun p => p.dist i k).tame.map_continuous (g := fun d : ℕ => (1 + (d : ℝ)) ^ Freedman.betaPar)
        continuous_of_discreteTopology) (fun κ hκ => ?_) (fun κ _ => .of_forall fun x => ?_) fun κ hκ => ?_
    · filter_upwards [h.base.win κ hκ] with x hx i k
      unfold torusSpatialWeight TrialConc.spatialWeight
      dsimp only
      rw [hx.dist]
    · exact locRun_f _ _ _
    · filter_upwards [(h.base.sites n).1 κ hκ, (h.base.sites (n + 1)).1 κ hκ] with x h1 h2 i hi
      rw [h2.kind] at hi
      rw [h1.kind]
      exact dstep_kind _ _ hi

end

end Anderson3D.PrefixRule
