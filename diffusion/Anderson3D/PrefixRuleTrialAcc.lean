import Anderson3D.PrefixRuleTrialRec

/-!
# The acceptance of a stored trial is stable

* `StQ l C Q` : the property `Q` is eventually true or eventually false, for all factors outside a countable set;
* `stable_recT` : the records at one prefix are tested stably, if they converge;
* `TrialX.stable_mid` : **the middle test `MidBound` of a stored trial is stable**. The order is: alarm and divisor tests at all
  prefixes; then the records, prefix after prefix.
-/

namespace Anderson3D.PrefixRule

open Set Filter Topology Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixGreen
open Anderson3D.GapLoc Anderson3D.GapTrans Anderson3D.AugSweep
open AndersonTools
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Stable properties -/

section StQ

variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {Q Q' : ℝ → X → Prop}

open Classical in
/-- The property is eventually constant, for all factors in `C` outside a countable set. -/
def StQ (l : ℝ → Filter X) (C : Set ℝ) (Q : ℝ → X → Prop) : Prop := StableOn l C fun κ x => decide (Q κ x)

lemma StQ.of {d : ℝ → X → Bool} (h : StableOn l C d) (hd : ∀ κ ∈ C, ∀ᶠ x in l κ, (d κ x = true ↔ Q κ x)) : StQ l C Q := by
  classical
  refine h.congr fun κ hκ => (hd κ hκ).mono fun x hx => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact hx

lemma StQ.dec [∀ κ x, Decidable (Q κ x)] (h : StQ l C Q) : StableOn l C fun κ x => decide (Q κ x) := by
  refine StableOn.congr h fun κ _ => .of_forall fun x => ?_
  exact decide_eq_decide.2 Iff.rfl

lemma StQ.mono (h : StQ l C Q) (hC : C' ⊆ C) : StQ l C' Q := StableOn.mono h hC

lemma StQ.congr (h : StQ l C Q) (hd : ∀ κ ∈ C, ∀ᶠ x in l κ, (Q κ x ↔ Q' κ x)) : StQ l C Q' := by
  classical
  exact StableOn.congr h fun κ hκ => (hd κ hκ).mono fun x hx => decide_eq_decide.2 hx

lemma StQ.const (q : Prop) : StQ l C fun _ _ => q := stableOn_const _

/-- The second property has to be studied only where the first one holds. -/
theorem StQ.and (h : StQ l C Q) (h' : StQ l {κ ∈ C | ∀ᶠ x in l κ, Q κ x} Q') : StQ l C fun κ x => Q κ x ∧ Q' κ x := by
  classical
  refine (StableOn.bind h (G := fun b κ x => b && decide (Q' κ x)) fun b => ?_).congr fun κ _ => .of_forall fun x => ?_
  · cases b
    · exact (stableOn_const false).congr fun κ _ => .of_forall fun x => rfl
    · refine StableOn.congr (StableOn.mono h' fun κ hκ => ⟨hκ.1, hκ.2.mono fun x hx => of_decide_eq_true hx⟩) fun κ _ =>
        .of_forall fun x => (Bool.true_and _).symm
  · by_cases h1 : Q κ x <;> by_cases h2 : Q' κ x <;> simp [h1, h2]

theorem StQ.and' (h : StQ l C Q) (h' : StQ l C Q') : StQ l C fun κ x => Q κ x ∧ Q' κ x := h.and (h'.mono fun _ hκ => hκ.1)

theorem StQ.imp (h : StQ l C Q) (h' : StQ l C Q') : StQ l C fun κ x => Q κ x → Q' κ x := by
  classical
  exact ((StableOn.prodMk h h').map fun b : Bool × Bool => !b.1 || b.2).congr fun κ _ => .of_forall fun x => by
    by_cases h1 : Q κ x <;> by_cases h2 : Q' κ x <;> simp [h1, h2]

theorem StQ.all {ι : Type*} [Finite ι] {Q : ι → ℝ → X → Prop} (h : ∀ i, StQ l C (Q i)) : StQ l C fun κ x => ∀ i, Q i κ x := by
  classical
  exact (StableOn.forall h).congr fun κ _ => .of_forall fun x => decide_eq_decide.2 (by simp)

/-- One property after the other. -/
theorem StQ.below {Q : ℕ → ℝ → X → Prop} (n : ℕ) (h : ∀ k < n, StQ l {κ ∈ C | ∀ᶠ x in l κ, ∀ j < k, Q j κ x} (Q k)) :
    StQ l C fun κ x => ∀ k < n, Q k κ x := by
  classical
  refine (StableOn.allBelow n (p := fun k κ x => decide (Q k κ x)) fun k hk => ?_).congr fun κ _ => .of_forall fun x =>
    decide_eq_decide.2 (by simp)
  refine StableOn.mono (h k hk) fun κ hκ => ⟨hκ.1, hκ.2.mono fun x hx i hi => of_decide_eq_true (hx i hi)⟩

/-- Case distinction. -/
theorem StQ.bind {S : Type*} [Countable S] {d : ℝ → X → S} (hd : StableOn l C d)
    (h : ∀ s, StQ l {κ ∈ C | ∀ᶠ x in l κ, d κ x = s} Q) : StQ l C Q := by
  classical
  exact StableOn.bind (G := fun _ κ x => decide (Q κ x)) hd h

/-- **A test with the factor.** -/
theorem StQ.thr {u v : ℝ → X → ℝ} (hu : TameOn l C u) (h0 : ∀ κ ∈ C, ¬ Tendsto (u κ) (l κ) (𝓝 0)) (hv : TameOn l C v) :
    StQ l C fun κ x => κ * v κ x ≤ u κ x :=
  StQ.of (stableOn_ge hu hv fun κ hκ h => h0 κ hκ h.1) fun _ _ => .of_forall fun _ => decide_eq_true_iff

end StQ

/-! ## The records at one prefix -/

variable {W : Type*} [Fintype W] [DecidableEq W]

section One

variable {P : ScaleParams} {H : HorizonConfig P} {s j : ℕ} {T : TileConfig P H s j} {ω : TileOmega P H T} {c : W ↪ Torus3D H.L}
  {p : TrD W} {pR : TrR}

/-- The tests of the records at one prefix in the chart. `K` are the tested sites of the passive records. -/
def RecT (κ : ℝ) (T : TileConfig P H s j) (A : ℝ) (c : W ↪ Torus3D H.L) (p : TrD W) (K : W → Prop) (st : TileExecState P H T) : Prop :=
  ((∀ i k, i ∈ p.test ∧ k ∈ p.test → κ * ‖st.recW (c i) (c k)‖ ≤ T.t ^ Freedman.sPar) ∧
    (∀ i, i ∈ p.test → κ * ‖st.recU (c i)‖ ≤ T.t ^ Freedman.sPar) ∧
    (∀ i, i ∈ p.test → κ * |st.recH (c i)| ≤ T.Hscale * T.t ^ (Freedman.kPar / 4)) ∧
    (∀ i, i ∈ p.test → κ * (2 * st.recS (c i)) ≤ T.t ^ (T.rExp - P.d_col))) ∧
  (κ * ‖st.recJ‖ ≤ T.t ^ (Freedman.aStarPar / 2) ∧ κ * ‖st.recL‖ ≤ T.t ^ (Freedman.aStarPar / 2) ∧
    κ * (10 * ‖GapAL.recLN T st‖) ≤ T.t ^ (Freedman.aStarPar / 2)) ∧
  (∀ i k, K i ∧ K k → κ * (2 * ‖st.recPassUnw (c i) (c k)‖) ≤ A) ∧ ∀ i k, K i ∧ K k → κ * (2 * ‖st.recPassWtd (c i) (c k)‖) ≤ A

omit [Fintype W] [DecidableEq W] in
/-- **The tests of the stored layer in the chart.** -/
theorem recT_iff (hp : InWin T ω c p pR) {κ A : ℝ} (hκ : 0 < κ) {K : Finset (Torus3D H.L)} (hK : ∀ z ∈ K, z ∈ Set.range c)
    {st : TileExecState P H T} : RecT κ T A c p (fun i => c i ∈ K) st ↔
      RecBound T A (1 / κ) (1 / (2 * κ)) (1 / (2 * κ)) K st ∧ ‖GapAL.recLN T st‖ ≤ 1 / κ / 10 * T.t ^ (Freedman.aStarPar / 2) := by
  have e1 : ∀ a b : ℝ, κ * a ≤ b ↔ a ≤ 1 / κ * b := fun a b => by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hκ, mul_comm]
  have e2 : ∀ a b : ℝ, κ * (2 * a) ≤ b ↔ a ≤ 1 / (2 * κ) * b := fun a b => by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity), show κ * (2 * a) = a * (2 * κ) by ring]
  have e3 : ∀ a b : ℝ, κ * (10 * a) ≤ b ↔ a ≤ 1 / κ / 10 * b := fun a b => by
    rw [div_div, one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity), show κ * (10 * a) = a * (κ * 10) by ring]
  have ht : ∀ {q : Torus3D H.L → Prop}, (∀ z ∈ T.Q_test, q z) ↔ ∀ i, i ∈ p.test → q (c i) := fun {q} => by
    rw [hp.test]; simp
  have hk : ∀ {q : Torus3D H.L → Prop}, (∀ z ∈ K, q z) ↔ ∀ i, c i ∈ K → q (c i) := fun {q} =>
    ⟨fun h i hi => h _ hi, fun h z hz => by obtain ⟨i, rfl⟩ := hK z hz; exact h i hz⟩
  unfold RecT
  simp only [e2, e3]
  simp only [e1]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, h8, h9⟩
    refine ⟨⟨ht.2 fun i hi => ht.2 fun k hk => h1 i k ⟨hi, hk⟩, ht.2 h2, ht.2 fun i hi => ?_, ht.2 h4, h5, h6,
      hk.2 fun i hi => hk.2 fun k hk => h8 i k ⟨hi, hk⟩, hk.2 fun i hi => hk.2 fun k hk => h9 i k ⟨hi, hk⟩⟩, h7⟩
    rw [mul_assoc]; exact h3 i hi
  · rintro ⟨h, h7⟩
    refine ⟨⟨fun i k hi => ht.1 (ht.1 h.W i hi.1) k hi.2, ht.1 h.U, fun i hi => ?_, ht.1 h.S⟩, ⟨h.J, h.Lf, h7⟩,
      fun i k hi => h.passU _ hi.1 _ hi.2, fun i k hi => h.passW _ hi.1 _ hi.2⟩
    rw [← mul_assoc]; exact ht.1 h.H4 i hi

end One

variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {s j : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)} {B : ∀ κ x, Finset (Torus3D (H κ x).L)}
  {E A : ℝ → X → ℝ} {rec : ∀ κ x, Torus3D (H κ x).L → SiteData} {mass : ∀ κ x, Torus3D (H κ x).L → ℝ}
  {sgn : ∀ κ x, Torus3D (H κ x).L → Bool} {ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)} {c : ∀ κ x, W ↪ Torus3D (H κ x).L}
  {p : ℝ → X → TrD W} {pR : ℝ → X → TrR} {t₀ : ℝ → ℝ} {st : ∀ κ x, TileExecState (P κ x) (H κ x) (T κ x)}

/-- The port records and the tested norm converge. -/
def TamePort (l : ℝ → Filter X) (C : Set ℝ) (st : ∀ κ x, TileExecState (P κ x) (H κ x) (T κ x)) : Prop :=
  TameOn l C (fun κ x => ‖(st κ x).recJ‖) ∧ TameOn l C (fun κ x => ‖(st κ x).recL‖) ∧
    TameOn l C fun κ x => ‖GapAL.recLN (T κ x) (st κ x)‖

/-- **The thresholds converge**, to positive limits. -/
structure ThrOn (l : ℝ → Filter X) (C : Set ℝ) (T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)) (A : ℝ → X → ℝ) (t₀ : ℝ → ℝ) :
    Prop where
  t : ∀ κ ∈ C, 0 < t₀ κ ∧ Tendsto (fun x => (T κ x).t) (l κ) (𝓝 (t₀ κ))
  tt : TameOn l C fun κ x => (T κ x).t
  e : TameOn l C fun κ x => (T κ x).rExp - (P κ x).d_col
  e1 : ∀ κ ∈ C, ∃ y, Tendsto (fun x => (T κ x).rExp - (P κ x).d_col) (l κ) (𝓝 y)
  A1 : ∀ κ ∈ C, ∀ᶠ x in l κ, 1 ≤ A κ x
  A : TameOn l C A

lemma ThrOn.mono (h : ThrOn l C T A t₀) (hC : C' ⊆ C) : ThrOn l C' T A t₀ :=
  ⟨fun κ hκ => h.t κ (hC hκ), h.tt.mono hC, h.e.mono hC, fun κ hκ => h.e1 κ (hC hκ), fun κ hκ => h.A1 κ (hC hκ), h.A.mono hC⟩

/-- Powers of the clock with a convergent exponent. -/
lemma ThrOn.pow [∀ κ, NeBot (l κ)] (h : ThrOn l C T A t₀) {e : ℝ → X → ℝ} (he : TameOn l C e)
    (h1 : ∀ κ ∈ C, ∃ y, Tendsto (e κ) (l κ) (𝓝 y)) :
    TameOn l C (fun κ x => (T κ x).t ^ e κ x) ∧ ∀ κ ∈ C, ¬ Tendsto (fun x => (T κ x).t ^ e κ x) (l κ) (𝓝 0) := by
  constructor
  · refine (h.tt.prodMk he).map (g := fun q : ℝ × ℝ => q.1 ^ q.2) fun κ hκ y hy => Real.continuousAt_rpow y (Or.inl ?_)
    obtain ⟨h2, h3⟩ := h.t κ hκ
    rw [tendsto_nhds_unique ((continuous_fst.tendsto y).comp hy) h3]; exact h2.ne'
  · intro κ hκ h0
    obtain ⟨h2, h3⟩ := h.t κ hκ
    obtain ⟨y, hy⟩ := h1 κ hκ
    exact (Real.rpow_pos_of_pos h2 y).ne' (tendsto_nhds_unique (h3.rpow hy (Or.inl h2.ne')) h0)

omit [DecidableEq W] in
/-- **The records of one prefix are tested stably.** -/
theorem stable_recT [∀ κ, NeBot (l κ)] (ht : ThrOn l C T A t₀) (hp : StableOn l C p) {K : ℝ → X → W → Prop}
    (hK : ∀ i, StQ l C fun κ x => K κ x i) (hr : TameRec l C c st) (hP : TamePort l C st) :
    StQ l C fun κ x => RecT κ (T κ x) (A κ x) (c κ x) (p κ x) (K κ x) (st κ x) := by
  classical
  have hts : ∀ i, StQ l C fun κ x => i ∈ (p κ x).test := fun i =>
    StQ.of (hp.map fun p => decide (i ∈ p.test)) fun κ _ => .of_forall fun x => decide_eq_true_iff
  have ex : ∀ a : ℝ, TameOn l C (fun κ x => (T κ x).t ^ a) ∧ ∀ κ ∈ C, ¬ Tendsto (fun x => (T κ x).t ^ a) (l κ) (𝓝 0) := fun a =>
    ht.pow (.const a) fun κ _ => ⟨a, tendsto_const_nhds⟩
  have hA0 : ∀ κ ∈ C, ¬ Tendsto (A κ) (l κ) (𝓝 0) := fun κ hκ h => by
    have := ge_of_tendsto h (ht.A1 κ hκ); linarith
  have hH : ∀ (κ : ℝ) (x : X), (T κ x).Hscale * (T κ x).t ^ (Freedman.kPar / 4) =
      (T κ x).t ^ (1 + Freedman.deltaPar + Freedman.kPar / 4) := fun κ x => (Real.rpow_add (T κ x).t_pos _ _).symm
  unfold RecT
  simp only [hH]
  refine StQ.and' ?_ (StQ.and' ?_ (StQ.and' ?_ ?_))
  · refine StQ.and' (StQ.all fun i => StQ.all fun k => StQ.imp ((hts i).and' (hts k)) (.thr (ex _).1 (ex _).2
      ((hr.W i k).map_continuous continuous_norm))) (StQ.and' ?_ (StQ.and' ?_ ?_))
    · exact StQ.all fun i => StQ.imp (hts i) (.thr (ex _).1 (ex _).2 ((hr.U i).map_continuous continuous_norm))
    · exact StQ.all fun i => StQ.imp (hts i) (.thr (ex _).1 (ex _).2 ((hr.Hs i).map_continuous continuous_abs))
    · exact StQ.all fun i => StQ.imp (hts i) (.thr (ht.pow ht.e ht.e1).1 (ht.pow ht.e ht.e1).2 (tame_mul (.const 2) (hr.S i)))
  · exact StQ.and' (.thr (ex _).1 (ex _).2 hP.1) (StQ.and' (.thr (ex _).1 (ex _).2 hP.2.1)
      (.thr (ex _).1 (ex _).2 (tame_mul (.const 10) hP.2.2)))
  · exact StQ.all fun i => StQ.all fun k => StQ.imp ((hK i).and' (hK k)) (.thr ht.A hA0
      (tame_mul (.const 2) ((hr.PU i k).map_continuous continuous_norm)))
  · exact StQ.all fun i => StQ.all fun k => StQ.imp ((hK i).and' (hK k)) (.thr ht.A hA0
      (tame_mul (.const 2) ((hr.PW i k).map_continuous continuous_norm)))

/-! ## The acceptance -/

/-- State of the trial after `n` steps. -/
local notation "run" => fun n κ x => locRun (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) n (ω κ x)

/-- The tests of the stored trial at all prefixes below `n`. -/
def PassB (T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)) (B : ∀ κ x, Finset (Torus3D (H κ x).L)) (E A : ℝ → X → ℝ)
    (rec : ∀ κ x, Torus3D (H κ x).L → SiteData) (mass : ∀ κ x, Torus3D (H κ x).L → ℝ) (sgn : ∀ κ x, Torus3D (H κ x).L → Bool)
    (ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)) (n : ℕ) (κ : ℝ) (x : X) : Prop :=
  ∀ i < n, PassTo (T κ x) (T κ x).t⁻¹ (A κ x) (1 / κ) (1 / (2 * κ)) (1 / (2 * κ))
    (locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x))
    (fun m => locRun (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) m (ω κ x)) i

/-- What the study of the port records gives. -/
def PortLim (l : ℝ → Filter X) (C : Set ℝ) (T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x))
    (B : ∀ κ x, Finset (Torus3D (H κ x).L)) (E A : ℝ → X → ℝ)
    (rec : ∀ κ x, Torus3D (H κ x).L → SiteData) (mass : ∀ κ x, Torus3D (H κ x).L → ℝ) (sgn : ∀ κ x, Torus3D (H κ x).L → Bool)
    (ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)) : Prop :=
  ∀ C' ⊆ C, ∀ n, (∀ κ ∈ C', ∀ᶠ x in l κ, DivGood T B E A rec mass sgn ω n κ x) →
    (∀ κ ∈ C', ∀ᶠ x in l κ, PassB T B E A rec mass sgn ω n κ x) →
    TamePort l C' fun κ x => locRun (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) n (ω κ x)

/-- **The middle test in terms of the divisor tests and the records.** -/
theorem mid_iff {κ : ℝ} {x : X} (hk : (H κ x).κ.val = κ) :
    MidBound (T κ x) (A κ x) (fun n => (run) n κ x) ↔
      (((run) (T κ x).numSlots κ x).spatialAlarm = false ∧ ∀ n < (T κ x).numSlots + 1, DivT T B E A rec mass sgn ω n κ x) ∧
        ∀ n < (T κ x).numSlots + 1, RecBound (T κ x) (A κ x) (1 / κ) (1 / (2 * κ)) (1 / (2 * κ))
          ((T κ x).K_0 ∩ ((run) 0 κ x).curSt.activeSet) ((run) n κ x) ∧
            ‖GapAL.recLN (T κ x) ((run) n κ x)‖ ≤ 1 / κ / 10 * (T κ x).t ^ (Freedman.aStarPar / 2) := by
  have hp : (T κ x).t ^ (-100 : ℝ) = (T κ x).t⁻¹ ^ 100 := by
    rw [Real.rpow_neg (T κ x).t_pos.le, inv_pow]
    congr 1
    exact_mod_cast Real.rpow_natCast (T κ x).t 100
  constructor
  · intro h
    refine ⟨⟨h.no_alarm, fun n hn => ⟨h.div_unit n (Nat.lt_succ_iff.1 hn), ?_⟩⟩, fun n hn => ?_⟩
    · have h1 := h.div_le n (Nat.lt_succ_iff.1 hn)
      rw [hp, hk] at h1
      exact h1
    · have h1 := h.records n (Nat.lt_succ_iff.1 hn)
      have h2 := h.lapN n (Nat.lt_succ_iff.1 hn)
      rw [hk] at h1 h2
      exact ⟨h1, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun n hn => ?_, fun n hn => (h2 n (Nat.lt_succ_iff.2 hn)).1, fun n hn => ?_, fun n hn => ?_⟩
    · rw [hk]; exact (h3 n (Nat.lt_succ_iff.2 hn)).1
    · rw [hp, hk]; exact (h2 n (Nat.lt_succ_iff.2 hn)).2
    · rw [hk]; exact (h3 n (Nat.lt_succ_iff.2 hn)).2

/-- **The acceptance of a stored trial is stable.** -/
theorem TrialX.stable_mid [∀ κ, NeBot (l κ)] (h : TrialX l C T B E A rec mass sgn ω c p pR t₀) (hC : C ⊆ Ioc (1 / 2) 1)
    (hk : ∀ κ ∈ C, ∀ᶠ x in l κ, (H κ x).κ.val = κ) (hK : ∀ i, StableOn l C fun κ x => decide (c κ x i ∈ (T κ x).K_0))
    (ht : ThrOn l C T A t₀) (hport : PortLim l C T B E A rec mass sgn ω) :
    StQ l C fun κ x => MidBound (T κ x) (A κ x) fun n => (run) n κ x := by
  refine StQ.bind (h.base.p.map fun p => p.N) fun N => ?_
  set C₁ := {κ ∈ C | ∀ᶠ x in l κ, (p κ x).N = N}
  have hC₁ : C₁ ⊆ C := fun κ hκ => hκ.1
  have hN : ∀ κ ∈ C₁, ∀ᶠ x in l κ, (T κ x).numSlots = N := fun κ hκ => by
    filter_upwards [h.base.win κ hκ.1, hκ.2] with x h1 h2
    exact h1.N.trans h2
  -- alarm and divisors
  have hQ1 : StQ l C₁ fun κ x => ((run) N κ x).spatialAlarm = false ∧ ∀ n < N + 1, DivT T B E A rec mass sgn ω n κ x := by
    refine StQ.and' ?_ ?_
    · obtain ⟨h1, h2, -⟩ := h.base.sites N
      refine (StQ.of (h2.map fun d => !d.alarm) fun κ hκ => (h1 κ hκ).mono fun x hx => ?_).mono hC₁
      rw [hx.alarm, Bool.not_eq_true']
    · refine StQ.below (N + 1) fun n _ => ?_
      obtain ⟨d, h1, h2⟩ := h.stable_div (fun κ hκ => (hC hκ).1) n
      exact (StQ.of h1 h2).mono fun κ hκ => hκ.1.1
  -- the records
  have hQ2 : StQ l {κ ∈ C₁ | ∀ᶠ x in l κ, ((run) N κ x).spatialAlarm = false ∧ ∀ n < N + 1, DivT T B E A rec mass sgn ω n κ x}
      fun κ x => ∀ n < N + 1, RecT κ (T κ x) (A κ x) (c κ x) (p κ x)
        (fun i => c κ x i ∈ (T κ x).K_0 ∩ ((run) 0 κ x).curSt.activeSet) ((run) n κ x) := by
    refine StQ.below (N + 1) fun n hn => ?_
    set C₂ := {κ ∈ {κ ∈ C₁ | ∀ᶠ x in l κ, ((run) N κ x).spatialAlarm = false ∧ ∀ n < N + 1, DivT T B E A rec mass sgn ω n κ x} |
      ∀ᶠ x in l κ, ∀ i < n, RecT κ (T κ x) (A κ x) (c κ x) (p κ x)
        (fun i => c κ x i ∈ (T κ x).K_0 ∩ ((run) 0 κ x).curSt.activeSet) ((run) i κ x)}
    have hC₂ : C₂ ⊆ C := fun κ hκ => hκ.1.1.1
    have hn' := Nat.lt_succ_iff.1 hn
    have hg : ∀ κ ∈ C₂, ∀ᶠ x in l κ, DivGood T B E A rec mass sgn ω n κ x := fun κ hκ => by
      filter_upwards [hκ.1.2, hN κ hκ.1.1] with x h1 h2
      exact ⟨hn'.trans h2.ge, alarm_before (ω κ x) hn' h1.1, fun i hi => h1.2 i (lt_of_le_of_lt hi hn)⟩
    have hpass : ∀ κ ∈ C₂, ∀ᶠ x in l κ, PassB T B E A rec mass sgn ω n κ x := fun κ hκ => by
      have hκC := hC (hC₂ hκ)
      filter_upwards [hκ.2, hg κ hκ, h.base.win κ (hC₂ hκ), (h.base.sites 0).1 κ (hC₂ hκ)] with x h1 h2 h3 h4 i hi
      refine ⟨alarm_before (ω κ x) hi.le h2.2.1, fun a ha => ?_, fun a ha => divT_one hκC.2 (h2.2.2 a (ha.trans hi.le))⟩
      refine ((recT_iff h3 (by linarith [hκC.1]) fun z hz => ?_).1 (h1 a (lt_of_le_of_lt ha hi))).1
      by_contra hc
      exact mem_act.1 (Finset.mem_inter.1 hz).2 (h4.off z hc)
    refine stable_recT (ht.mono hC₂) (h.base.p.mono hC₂) (fun i => ?_)
      ((h.mono hC₂).tame_rec (fun κ hκ => (hC (hC₂ hκ)).2) n hg) (hport C₂ hC₂ n hg hpass)
    obtain ⟨h1, h2, -⟩ := h.base.sites 0
    refine (StQ.of (((hK i).prodMk (h2.map fun d => d.kind i)).map fun q : Bool × SiteKind => q.1 && decide (q.2 ≠ .terminal))
      fun κ hκ => (h1 κ hκ).mono fun x hx => ?_).mono hC₂
    rw [Finset.mem_inter, mem_act, hx.kind, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  refine (hQ1.and hQ2).congr fun κ hκ => ?_
  have hκC := hC hκ.1
  filter_upwards [hN κ hκ, hk κ hκ.1, h.base.win κ hκ.1, (h.base.sites 0).1 κ hκ.1] with x h1 h2 h3 h4
  rw [mid_iff h2, h1]
  refine and_congr_right fun _ => forall₂_congr fun n _ => recT_iff h3 (by linarith [hκC.1]) fun z hz => ?_
  by_contra hc
  exact mem_act.1 (Finset.mem_inter.1 hz).2 (h4.off z hc)

end

end Anderson3D.PrefixRule
