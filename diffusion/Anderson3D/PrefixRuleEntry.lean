import Anderson3D.PrefixRuleTame
import Anderson3D.AugRunStoredBlk

/-!
# The entering state of a stored trial converges, and the divisors along the trial

* `pullD`, `pullR` : the entering state of the stored trial in the chart; `relM_init`;
* `low_of_entry` : along the stored trial the divisors of `rstep` are at least `X ^ -5`, `X = 1/t`. This is the closeness of the stored
  coordinates to exact ones (`GapTrans.RelD.crd`); it holds as long as there is no alarm, and after an alarm there is no division;
* `stable_pullD`, `tame_pullR` : if the discrete records in the chart are eventually constant and the real ones converge, the same
  holds for the entering state of the trial, after the conversion of coupled sites;
* `tame_trialDiag` : the diagonal of the box operator converges;
* `tame_trial_sites` : **all site data of the stored trial converge at every step**.
-/

namespace Anderson3D.PrefixRule

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapLoc Anderson3D.PrefixTree Anderson3D.PrefixLim
open Anderson3D.GapTrans Anderson3D.GapA.Exec Anderson3D.AugSweep
open AndersonTools

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W]

section One

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- Discrete part of an entering state in the chart. The saved sign is kept where the trial may read it. -/
def pullD (lt : Bool) (c : W ↪ Torus3D H.L) (st : TileExecState P H T) (S : List W) : MD W where
  idx := 0
  rem := S
  kind i := (st.curSt.site (c i)).kind
  pend i := (st.curSt.site (c i)).pending
  sgn i := sread lt (st.curSt.site (c i)).kind (st.curSt.site (c i)).pending && st.savedSign (c i)
  ed := ∅
  mks := ∅
  alarm := false

/-- Real part of an entering state in the chart. -/
def pullR (c : W ↪ Torus3D H.L) (st : TileExecState P H T) : MR W where
  a i := (st.curSt.site (c i)).a
  ℓ i := (st.curSt.site (c i)).ℓ
  r i := (st.curSt.site (c i)).rExact
  sA i := if (st.curSt.site (c i)).kind = .terminal then 1 else st.sqrtA (c i)
  m i := st.portMass (c i)
  cum _ := 0

variable {B : Finset (Torus3D H.L)} {E : ℝ} {rec : Torus3D H.L → SiteData} {mass : Torus3D H.L → ℝ} {sgn : Torus3D H.L → Bool}
  {ω : TileOmega P H T} {c : W ↪ Torus3D H.L} {p : TrD W} {pR : TrR}

omit [Fintype W] [DecidableEq W] in
/-- The entering state in the chart, if the chart contains the box. -/
theorem relM_init (hp : InWin T ω c p pR) (hB : ∀ z ∈ B, z ∈ Set.range c) (rec : Torus3D H.L → SiteData) (mass : Torus3D H.L → ℝ)
    (sgn : Torus3D H.L → Bool) :
    RelM p.late c (locInit T B E rec mass sgn) (pullD p.late c (locInit T B E rec mass sgn) p.slots) (pullR c (locInit T B E rec mass sgn)) := by
  refine ⟨rfl, rfl, rfl, hp.slots, fun z hz => ?_, fun _ => rfl, fun _ => rfl,
    fun i hi => ?_, rfl, rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun i hi => (ite_eq_right hi).symm, fun _ => rfl, fun _ => rfl⟩
  swap
  · change _ = (sread p.late ((locInit T B E rec mass sgn).curSt.site (c i)).kind ((locInit T B E rec mass sgn).curSt.site (c i)).pending && _)
    rw [show sread p.late ((locInit T B E rec mass sgn).curSt.site (c i)).kind
      ((locInit T B E rec mass sgn).curSt.site (c i)).pending = true from hi, Bool.true_and]
  refine (preconvertStateM_kind_terminal T.t _ _ _ z).2 ?_
  unfold locState
  dsimp only
  rw [ite_eq_right fun h => hz (hB z h)]
  rfl

/-- **The trial in the chart.** -/
theorem relM_loc (hp : InWin T ω c p pR) (hB : ∀ z ∈ B, z ∈ Set.range c) (A : ℝ) (n : ℕ) :
    RelM p.late c (locRun T B E rec mass sgn A n ω) (drun p (pullD p.late c (locInit T B E rec mass sgn) p.slots) n)
      (rrun p pR (pullD p.late c (locInit T B E rec mass sgn) p.slots) (pullR c (locInit T B E rec mass sgn)) n) :=
  relM_run hp A B E rec mass sgn (relM_init hp hB rec mass sgn) n

/-- **Divisors along the stored trial.** -/
theorem low_of_entry {X A : ℝ} (hp : InWin T ω c p pR) (hB : ∀ z ∈ B, z ∈ Set.range c) (I : StoredEntry T X A B E rec mass sgn) (n : ℕ) :
    Low (ev p (drun p (pullD p.late c (locInit T B E rec mass sgn) p.slots) n)).1
      (rrun p pR (pullD p.late c (locInit T B E rec mass sgn) p.slots) (pullR c (locInit T B E rec mass sgn)) n) (X ^ 5)⁻¹ := by
  have hR := relM_loc (E := E) (rec := rec) (mass := mass) (sgn := sgn) hp hB A n
  obtain ⟨η, C1, u0, ρ', N, K, st, m, σ, I1, I2⟩ := I
  obtain ⟨δ, R, E', -, -⟩ := I1.core I2 ω
  generalize hd : drun p (pullD p.late c (locInit T B E rec mass sgn) p.slots) n = d at hR ⊢
  generalize rrun p pR (pullD p.late c (locInit T B E rec mass sgn) p.slots) (pullR c (locInit T B E rec mass sgn)) n = ρ at hR ⊢
  have hX := E'.D.hX
  unfold ev
  by_cases h1 : d.idx < p.N
  swap
  · rw [ite_eq_right h1]; trivial
  rw [ite_eq_left h1]
  by_cases h2 : d.alarm = true
  · rw [ite_eq_left h2]; trivial
  rw [ite_eq_right h2]
  by_cases h3 : p.draw d.idx < d.rem.length
  swap
  · rw [dite_eq_right h3]; trivial
  rw [dite_eq_left h3]
  dsimp only
  obtain ⟨x, hx⟩ : ∃ x, x = d.rem[p.draw d.idx] := ⟨_, rfl⟩
  rw [← hx]
  by_cases h4 : d.kind x = .terminal
  · rw [ite_eq_left h4]; trivial
  rw [ite_eq_right h4]
  -- the drawn site is active in both runs
  have hidx : (locRun T B E rec mass sgn A n ω).stepIdx = n := by
    rw [locRun_eq_iterFree]; exact iterFree_stepIdx T A ω _ rfl n
  have hn : n ≤ T.numSlots := by rw [hp.N]; rw [← hR.idx, hidx] at h1; exact h1.le
  obtain ⟨a1, a2⟩ := relD_run (A := A) E'.D ω n hn
  have hal : (iterFree T A ω (initTileExecStateM T st m σ) n).spatialAlarm = false := by
    rw [← a1, ← locRun_eq_iterFree, hR.alarm]; exact Bool.eq_false_iff.2 h2
  have D := a2 hal
  rw [← locRun_eq_iterFree] at D
  have hxB : c x ∈ B := by
    by_contra h
    exact h4 ((hR.kind x).symm.trans (D.off _ h))
  have hke : ((iterFree T A ω (initTileExecStateM T st m σ) n).curSt.site (c x)).kind = d.kind x := by
    rw [← D.kind _ hxB, hR.kind]
  have hcr := D.crd _ hxB (by rw [hke]; exact h4)
  have hxr : c x ∈ (iterFree T A ω (initTileExecStateM T st m σ) n).remSlots := by
    rw [← D.rem, hR.rem, hx]
    exact List.mem_map_of_mem (List.getElem_mem h3)
  by_cases h5 : d.kind x = .auxiliary ∨ p.allAux = true
  · rw [ite_eq_left h5]
    have hnc : ((iterFree T A ω (initTileExecStateM T st m σ) n).curSt.site (c x)).kind ≠ .coupled := by
      rcases h5 with h5 | h5
      · rw [hke, h5]; decide
      · rw [(D.fresh _ hxr (by rw [hke]; exact h4)).1]
        exact E'.D.aux (hp.allAux.trans h5) _ (D.remS _ hxr)
    change (X ^ 5)⁻¹ ≤ ρ.ℓ x
    rw [← hR.ℓ, D.ell _ hxB]
    refine le_trans ?_ (hcr.lB hnc)
    exact inv_anti₀ (by linarith) (by simpa using pow_le_pow_X hX (show 1 ≤ 5 by norm_num))
  rw [ite_eq_right h5]
  by_cases h6 : p.late = true ∧ p.flip x = true
  · rw [ite_eq_left h6]
    split_ifs <;> trivial
  rw [ite_eq_right h6]
  change (X ^ 5)⁻¹ ≤ (ρ.r x).im
  rw [← hR.r]
  exact hcr.imH

/-- Real part of the normalisation of an active entering site. -/
theorem entry_re {X A : ℝ} (ω : TileOmega P H T) (I : StoredEntry T X A B E rec mass sgn) {z : Torus3D H.L} (hz : z ∈ B)
    (hk : ((locInit T B E rec mass sgn).curSt.site z).kind ≠ .terminal) :
    2 ≤ X ∧ (X ^ 2)⁻¹ ≤ (sA (((locInit T B E rec mass sgn).curSt.site z).kind = .coupled) ((locInit T B E rec mass sgn).curSt.site z).a
      ((locInit T B E rec mass sgn).curSt.site z).ℓ ((locInit T B E rec mass sgn).portMass z * T.t)
      ((locInit T B E rec mass sgn).curSt.site z).rExact).re := by
  obtain ⟨η, C1, u0, ρ', N, K, st, m, σ, I1, I2⟩ := I
  obtain ⟨δ, R, E', -, -⟩ := I1.core I2 ω
  have hX := E'.D.hX
  refine ⟨hX, ?_⟩
  have hi := E'.D.ini z hz (by rw [← E'.D.kind z hz]; exact hk)
  have hb := (hi.base hX E'.D.hδ E'.D.hs).AN.2.2
  rw [E'.D.a z hz, E'.D.ell z hz, E'.D.mass z hz]
  have hkk := E'.D.kind z hz
  have hq := half_ge_inv hX
  by_cases hc : ((initTileExecStateM T st m σ : TileExecState P H T).curSt.site z).kind = .coupled
  · have h1 := hi.reA hc
    have h2 := (Complex.abs_re_le_norm _).trans (hb.trans (small_of hX E'.D.hδ E'.D.hs (n := 9) (m := 2) (by norm_num)))
    rw [Complex.sub_re] at h2
    have h3 := (abs_le.1 h2).2
    have h4 : ((locInit T B E rec mass sgn).curSt.site z).kind = .coupled := hkk.trans hc
    unfold sA at h1 h3 ⊢
    rw [ite_eq_left hc] at h1 h3
    rw [ite_eq_left hc] at h3
    rw [ite_eq_left h4]
    linarith
  · have h4 : ¬ ((locInit T B E rec mass sgn).curSt.site z).kind = .coupled := fun h => hc (hkk.symm.trans h)
    unfold sA
    rw [ite_eq_right h4, Complex.ofReal_re]
    refine le_trans ?_ (hi.lB hc)
    exact inv_anti₀ (by linarith) (by nlinarith)

/-- Slots enter at mass `1`. -/
theorem entry_mass {X A : ℝ} (ω : TileOmega P H T) (I : StoredEntry T X A B E rec mass sgn) {z : Torus3D H.L} (hz : z ∈ B)
    (hs : z ∈ T.slotList) (hk : ((locInit T B E rec mass sgn).curSt.site z).kind ≠ .terminal) :
    (locInit T B E rec mass sgn).portMass z = 1 := by
  obtain ⟨η, C1, u0, ρ', N, K, st, m, σ, I1, I2⟩ := I
  obtain ⟨δ, R, E', -, -⟩ := I1.core I2 ω
  rw [E'.D.mass z hz]
  exact E'.D.slotMass z hs (by rw [← E'.D.kind z hz]; exact hk)

/-- Kind and pending flag of the entering state, read in the chart. -/
def kindW (b : Bool) (k : SiteKind) : SiteKind := if b = true then k else .terminal

/-- **Converted sites, read in the chart** (`TileConfig.preconvSet`). -/
def PreW (p : TrD W) (K : W → SiteKind) (D : W → Bool) (i : W) : Prop :=
  i ∈ p.slots ∧ K i ≠ .terminal ∧
    (p.allAux = true ∨ D i = true ∨ ∃ j, K j ≠ .terminal ∧ D j = true ∧ p.dist i j ≤ 10 * p.bcap * p.rad)

omit [Fintype W] [DecidableEq W] in
theorem pre_iff (hp : InWin T ω c p pR) {st : GlobalStageState H.L} {K : W → SiteKind} {D : W → Bool}
    (hoff : ∀ z, z ∉ Set.range c → (st.site z).kind = .terminal) (hK : ∀ i, (st.site (c i)).kind = K i)
    (hD : ∀ i, K i ≠ .terminal → (st.site (c i)).pending = D i) (i : W) : c i ∈ T.preconvSet st ↔ PreW p K D i := by
  have hact : ∀ j, c j ∈ st.activeSet ↔ K j ≠ .terminal := fun j => by simp [GlobalStageState.activeSet, hK]
  have hpd : ∀ j, c j ∈ st.pendingSet ↔ K j ≠ .terminal ∧ D j = true := fun j => by
    simp only [GlobalStageState.pendingSet, Finset.mem_filter, Finset.mem_univ, true_and, hK]
    exact and_congr_right fun h => by rw [hD j h]
  have hsl : c i ∈ T.Q_tile ↔ i ∈ p.slots := by
    unfold TileConfig.Q_tile
    rw [List.mem_toFinset, hp.slots, List.mem_map]
    exact ⟨fun ⟨j, hj, h⟩ => c.injective h ▸ hj, fun h => ⟨i, h, rfl⟩⟩
  unfold TileConfig.preconvSet PreW
  rw [hp.allAux]
  by_cases ha : p.allAux = true
  · rw [ite_eq_left ha, Finset.mem_inter, hsl, hact]
    simp [ha]
  · rw [ite_eq_right ha, Finset.mem_inter, hsl, Finset.mem_union, hpd]
    refine and_congr_right fun _ => ?_
    have hg : c i ∈ T.guardSet st ↔ K i ≠ .terminal ∧ ∃ j, K j ≠ .terminal ∧ D j = true ∧ p.dist i j ≤ 10 * p.bcap * p.rad := by
      unfold TileConfig.guardSet
      rw [Finset.mem_filter, hact]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro ⟨z, hz, h⟩
        obtain ⟨j, rfl⟩ : z ∈ Set.range c := by
          by_contra hn
          have h1 := hoff z hn
          simp [GlobalStageState.pendingSet, h1] at hz
        rw [hp.dist, hp.bcap, hp.rad] at h
        exact ⟨j, ((hpd j).1 hz).1, ((hpd j).1 hz).2, h⟩
      · rintro ⟨j, h1, h2, h3⟩
        exact ⟨c j, (hpd j).2 ⟨h1, h2⟩, by rwa [hp.dist, hp.bcap, hp.rad]⟩
    rw [hg]
    have ha' : (p.allAux = true) = False := eq_false ha
    rw [ha', false_or]
    tauto

end One

/-! ## Convergence of the entering state -/

section Family

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {s j : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)} {B : ∀ κ x, Finset (Torus3D (H κ x).L)}
  {E A : ℝ → X → ℝ} {rec : ∀ κ x, Torus3D (H κ x).L → SiteData} {mass : ∀ κ x, Torus3D (H κ x).L → ℝ}
  {sgn : ∀ κ x, Torus3D (H κ x).L → Bool} {ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)} {c : ∀ κ x, W ↪ Torus3D (H κ x).L}
  {p : ℝ → X → TrD W} {pR : ℝ → X → TrR}

/-- **The records which a trial reads converge in the chart.** The saved sign is asked only where the trial may read it (`sread`; `lt` is the
late regime): at an auxiliary site `a` may tend to `0`. -/
structure RecW (l : ℝ → Filter X) (C : Set ℝ) (lt : ℝ → X → Bool) (B : ∀ κ x, Finset (Torus3D (H κ x).L)) (rec : ∀ κ x, Torus3D (H κ x).L → SiteData)
    (mass : ∀ κ x, Torus3D (H κ x).L → ℝ) (sgn : ∀ κ x, Torus3D (H κ x).L → Bool) (c : ∀ κ x, W ↪ Torus3D (H κ x).L) : Prop where
  inB : ∀ i, StableOn l C fun κ x => decide (c κ x i ∈ B κ x)
  kind : ∀ i, StableOn l C fun κ x => (rec κ x (c κ x i)).kind
  pend : ∀ i, StableOn l C fun κ x => (rec κ x (c κ x i)).pending
  sgn : ∀ i, StableOn l C fun κ x =>
    sread (lt κ x) (rec κ x (c κ x i)).kind (rec κ x (c κ x i)).pending && sgn κ x (c κ x i)
  a : ∀ i, TameOn l C fun κ x => (rec κ x (c κ x i)).a
  ℓ : ∀ i, TameOn l C fun κ x => (rec κ x (c κ x i)).ℓ
  r : ∀ i, TameOn l C fun κ x => (rec κ x (c κ x i)).rStored
  m : ∀ i, TameOn l C fun κ x => mass κ x (c κ x i)

/-- **The shape and the parameters of the trial converge**, and its entering state is one of the run. -/
structure TrialW (l : ℝ → Filter X) (C : Set ℝ) (T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x))
    (B : ∀ κ x, Finset (Torus3D (H κ x).L)) (E A : ℝ → X → ℝ) (rec : ∀ κ x, Torus3D (H κ x).L → SiteData)
    (mass : ∀ κ x, Torus3D (H κ x).L → ℝ) (sgn : ∀ κ x, Torus3D (H κ x).L → Bool)
    (ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)) (c : ∀ κ x, W ↪ Torus3D (H κ x).L) (p : ℝ → X → TrD W) (pR : ℝ → X → TrR)
    (t₀ : ℝ → ℝ) : Prop where
  win : ∀ κ ∈ C, ∀ᶠ x in l κ, InWin (T κ x) (ω κ x) (c κ x) (p κ x) (pR κ x)
  box : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ z ∈ B κ x, z ∈ Set.range (c κ x)
  recs : RecW l C (fun κ x => (p κ x).late) B rec mass sgn c
  p : StableOn l C p
  pR : TameP l C pR
  t : ∀ κ ∈ C, 0 < t₀ κ ∧ Tendsto (fun x => (T κ x).t) (l κ) (𝓝 (t₀ κ))
  entry : ∀ κ ∈ C, ∀ᶠ x in l κ, StoredEntry (T κ x) (T κ x).t⁻¹ (A κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)

omit [Fintype W] [DecidableEq W] in
lemma RecW.mono {C' : Set ℝ} {lt : ℝ → X → Bool} (h : RecW l C lt B rec mass sgn c) (hC : C' ⊆ C) : RecW l C' lt B rec mass sgn c :=
  ⟨fun i => (h.inB i).mono hC, fun i => (h.kind i).mono hC, fun i => (h.pend i).mono hC, fun i => (h.sgn i).mono hC,
    fun i => (h.a i).mono hC, fun i => (h.ℓ i).mono hC, fun i => (h.r i).mono hC, fun i => (h.m i).mono hC⟩

omit [Fintype W] [DecidableEq W] in
lemma TrialW.mono {t₀ : ℝ → ℝ} {C' : Set ℝ} (h : TrialW l C T B E A rec mass sgn ω c p pR t₀) (hC : C' ⊆ C) :
    TrialW l C' T B E A rec mass sgn ω c p pR t₀ :=
  ⟨fun κ hκ => h.win κ (hC hκ), fun κ hκ => h.box κ (hC hκ), h.recs.mono hC, h.p.mono hC, h.pR.mono hC,
    fun κ hκ => h.t κ (hC hκ), fun κ hκ => h.entry κ (hC hκ)⟩

variable {t₀ : ℝ → ℝ}

omit [Fintype W] [DecidableEq W] in
/-- Powers of the clock stay away from `0`. -/
lemma TrialW.low (h : TrialW l C T B E A rec mass sgn ω c p pR t₀) (n : ℕ) {κ : ℝ} (hκ : κ ∈ C) :
    ∃ a > 0, ∀ᶠ x in l κ, a ≤ ((T κ x).t⁻¹ ^ n)⁻¹ := by
  obtain ⟨h1, h2⟩ := h.t κ hκ
  refine ⟨t₀ κ ^ n / 2, half_pos (pow_pos h1 n), ?_⟩
  filter_upwards [(h2.pow n).eventually_const_lt (half_lt_self (pow_pos h1 n))] with x hx
  rw [inv_pow, inv_inv]; exact hx.le

omit [Fintype W] [DecidableEq W] in
/-- Kinds of the entering state before the conversion. -/
lemma TrialW.stable_kind (h : TrialW l C T B E A rec mass sgn ω c p pR t₀) (i : W) :
    StableOn l C fun κ x => kindW (decide (c κ x i ∈ B κ x)) (rec κ x (c κ x i)).kind :=
  stable_map₂ (h.recs.inB i) (h.recs.kind i) kindW

omit [DecidableEq W] in
/-- The conversion is stable. -/
theorem TrialW.stable_pre (h : TrialW l C T B E A rec mass sgn ω c p pR t₀) (i : W) :
    StableOn l C fun κ x => decide (c κ x i ∈ (T κ x).preconvSet
      (locState (B κ x) (s κ x) ((H κ x).clock (s κ x)) ((H κ x).clock 0) (E κ x) (rec κ x))) := by
  classical
  have h1 := h.p.prodMk ((StableOn.pi h.stable_kind).prodMk (StableOn.pi h.recs.pend))
  refine (h1.map fun q : TrD W × (W → SiteKind) × (W → Bool) => decide (PreW q.1 q.2.1 q.2.2 i)).congr fun κ hκ => ?_
  filter_upwards [h.win κ hκ, h.box κ hκ] with x h2 h3
  refine decide_eq_decide.2 (pre_iff h2 (fun z hz => ?_) (fun k => ?_) (fun k hk => ?_) i).symm
  · unfold locState; dsimp only; rw [ite_eq_right fun h => hz (h3 z h)]; rfl
  · unfold locState kindW; dsimp only
    by_cases hB : c κ x k ∈ B κ x
    · rw [ite_eq_left hB, ite_eq_left (decide_eq_true hB)]
    · rw [ite_eq_right hB, ite_eq_right (by simpa using hB)]; rfl
  · unfold locState; dsimp only
    by_cases hB : c κ x k ∈ B κ x
    · rw [ite_eq_left hB]
    · exact absurd (ite_eq_right (by simpa using hB)) hk

/-- The entering state of the trial. -/
local notation "ini" => fun κ x => locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)

omit [Fintype W] [DecidableEq W] in
/-- Fields of an entering site. -/
lemma loc_site (κ : ℝ) (x : X) (z : Torus3D (H κ x).L) :
    ((ini) κ x).curSt.site z = if z ∈ (T κ x).preconvSet
      (locState (B κ x) (s κ x) ((H κ x).clock (s κ x)) ((H κ x).clock 0) (E κ x) (rec κ x)) then
        preconvertSite ((if z ∈ B κ x then mass κ x z else 0) * (T κ x).t)
          (if z ∈ B κ x then { rec κ x z with rExact := (rec κ x z).rStored } else voidSite)
      else if z ∈ B κ x then { rec κ x z with rExact := (rec κ x z).rStored } else voidSite := rfl

/-- What decides the form of an entering site. -/
def code (T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)) (B : ∀ κ x, Finset (Torus3D (H κ x).L)) (E : ℝ → X → ℝ)
    (rec : ∀ κ x, Torus3D (H κ x).L → SiteData) (c : ∀ κ x, W ↪ Torus3D (H κ x).L) (i : W) (κ : ℝ) (x : X) : Bool × Bool × SiteKind :=
  (decide (c κ x i ∈ B κ x), decide (c κ x i ∈ (T κ x).preconvSet
      (locState (B κ x) (s κ x) ((H κ x).clock (s κ x)) ((H κ x).clock 0) (E κ x) (rec κ x))), (rec κ x (c κ x i)).kind)

/-- Kind after the conversion. -/
def kindC (q : Bool × Bool × SiteKind) : SiteKind :=
  if q.1 = true then if q.2.1 = true ∧ q.2.2 = .coupled then .auxiliary else q.2.2 else .terminal

omit [Fintype W] [DecidableEq W] in
lemma ini_kind (κ : ℝ) (x : X) (i : W) : (((ini) κ x).curSt.site (c κ x i)).kind = kindC (code T B E rec c i κ x) := by
  rw [loc_site]
  unfold kindC code preconvertSite
  by_cases h1 : c κ x i ∈ B κ x
  · by_cases h2 : c κ x i ∈ (T κ x).preconvSet
      (locState (B κ x) (s κ x) ((H κ x).clock (s κ x)) ((H κ x).clock 0) (E κ x) (rec κ x))
    · simp only [h1, h2, ite_true, decide_true, true_and]
      split_ifs <;> rfl
    · simp only [h1, h2, ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true, false_and]
  · simp only [h1, ite_false, decide_false, Bool.false_eq_true]
    split_ifs <;> simp_all [voidSite]

omit [DecidableEq W] in
theorem TrialW.stable_code (h : TrialW l C T B E A rec mass sgn ω c p pR t₀) (i : W) : StableOn l C (code T B E rec c i) :=
  (h.recs.inB i).prodMk ((h.stable_pre i).prodMk (h.recs.kind i))

omit [DecidableEq W] in
/-- **The discrete part of the entering state is stable.** -/
theorem TrialW.stable_pullD (h : TrialW l C T B E A rec mass sgn ω c p pR t₀) :
    StableOn l C fun κ x => pullD (p κ x).late (c κ x) ((ini) κ x) (p κ x).slots := by
  have h1 := h.p.prodMk ((StableOn.pi h.stable_code).prodMk (((StableOn.pi h.recs.inB).prodMk (StableOn.pi h.recs.pend)).prodMk
    (StableOn.pi h.recs.sgn)))
  refine (h1.map fun q : TrD W × (W → Bool × Bool × SiteKind) × ((W → Bool) × (W → Bool)) × (W → Bool) =>
    ({ idx := 0, rem := q.1.slots, kind := fun i => kindC (q.2.1 i), pend := fun i => if q.2.2.1.1 i = true then q.2.2.1.2 i else false,
       sgn := fun i => sread q.1.late (kindC (q.2.1 i)) (if q.2.2.1.1 i = true then q.2.2.1.2 i else false) && (if q.2.2.1.1 i = true then q.2.2.2 i else false), ed := ∅, mks := ∅, alarm := false } : MD W)).congr
    fun κ _ => .of_forall fun x => ?_
  unfold pullD
  have e1 : ∀ i, kindC (code T B E rec c i κ x) = (((ini) κ x).curSt.site (c κ x i)).kind := fun i => (ini_kind κ x i).symm
  have e2 : ∀ i, (if decide (c κ x i ∈ B κ x) = true then (rec κ x (c κ x i)).pending else false) =
      (((ini) κ x).curSt.site (c κ x i)).pending := fun i => by
    rw [loc_site]
    unfold preconvertSite
    split_ifs <;> simp_all [voidSite]
  have e3 : ∀ i, (sread (p κ x).late (((ini) κ x).curSt.site (c κ x i)).kind (((ini) κ x).curSt.site (c κ x i)).pending &&
      if decide (c κ x i ∈ B κ x) = true then
        sread (p κ x).late (rec κ x (c κ x i)).kind (rec κ x (c κ x i)).pending && sgn κ x (c κ x i) else false) =
      (sread (p κ x).late (((ini) κ x).curSt.site (c κ x i)).kind (((ini) κ x).curSt.site (c κ x i)).pending &&
        ((ini) κ x).savedSign (c κ x i)) := fun i => by
    have e4 : ((ini) κ x).savedSign (c κ x i) = if c κ x i ∈ B κ x then sgn κ x (c κ x i) else false := rfl
    rw [e4]
    by_cases hB : c κ x i ∈ B κ x
    swap
    · simp only [hB, ite_false, decide_false, Bool.false_eq_true]
    rw [ite_eq_left (decide_eq_true hB), ite_eq_left hB, ← Bool.and_assoc]
    congr 1
    rw [← e2 i, ite_eq_left (decide_eq_true hB), ini_kind]
    unfold kindC code
    dsimp only
    rw [ite_eq_left (decide_eq_true hB)]
    split_ifs with h5
    · rw [h5.2]; simp [sread]
    · rw [Bool.and_self]
  simp only [e1, e2, e3]

/-- Site data after the conversion of a coupled site, as a function of `a, r, τ`. -/
def convA (a τ : ℝ) (r : ℂ) : ℝ :=
  ((a : ℂ) - (τ : ℂ) * r).re + τ * (‖Replay.A_coupled a τ r‖ ^ 2 * (r / Replay.A_coupled a τ r).re)

/-- Active variable after the conversion. -/
def convR (a τ : ℝ) (r : ℂ) : ℂ := ((‖Replay.A_coupled a τ r‖ ^ 2 * (r / Replay.A_coupled a τ r).re : ℝ) : ℂ) + (r.im : ℂ) * Complex.I

lemma convR_eq {a τ : ℝ} {r : ℂ} (hτ : τ ≠ 0) : ((convA a τ r : ℂ) - ((a : ℂ) - (τ : ℂ) * r)) / (τ : ℂ) = convR a τ r := by
  have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
  rw [div_eq_iff hτ']
  unfold convA convR
  apply Complex.ext
  · simp; ring
  · simp; ring

omit [DecidableEq W] in
/-- **The site data of the entering state converge.** -/
theorem TrialW.tame_site [∀ κ, NeBot (l κ)] (h : TrialW l C T B E A rec mass sgn ω c p pR t₀) (i : W) :
    (TameOn l C fun κ x => (((ini) κ x).curSt.site (c κ x i)).a) ∧ (TameOn l C fun κ x => (((ini) κ x).curSt.site (c κ x i)).ℓ) ∧
      TameOn l C fun κ x => (((ini) κ x).curSt.site (c κ x i)).rExact := by
  classical
  have key : ∀ q : Bool × Bool × SiteKind,
      TameOn l {κ ∈ C | ∀ᶠ x in l κ, code T B E rec c i κ x = q} fun κ x => ((((ini) κ x).curSt.site (c κ x i)).a,
        (((ini) κ x).curSt.site (c κ x i)).ℓ, (((ini) κ x).curSt.site (c κ x i)).rExact) := by
    rintro ⟨b, pr, k⟩
    have hC : {κ ∈ C | ∀ᶠ x in l κ, code T B E rec c i κ x = (b, pr, k)} ⊆ C := fun κ hκ => hκ.1
    cases b with
    | false =>
      refine (TameOn.const ((0 : ℝ), (1 : ℝ), (0 : ℂ))).congr fun κ hκ => ?_
      filter_upwards [hκ.2] with x hx
      have h1 : ¬ c κ x i ∈ B κ x := of_decide_eq_false (congrArg Prod.fst hx)
      rw [loc_site, ite_eq_right h1, ite_eq_right h1]
      unfold preconvertSite
      split_ifs <;> simp_all [voidSite]
    | true =>
      have hb : ∀ κ ∈ {κ ∈ C | ∀ᶠ x in l κ, code T B E rec c i κ x = (true, pr, k)}, ∀ᶠ x in l κ,
          c κ x i ∈ B κ x ∧ (c κ x i ∈ (T κ x).preconvSet
            (locState (B κ x) (s κ x) ((H κ x).clock (s κ x)) ((H κ x).clock 0) (E κ x) (rec κ x)) ↔ pr = true) ∧
            (rec κ x (c κ x i)).kind = k := fun κ hκ => hκ.2.mono fun x hx => by
        unfold code at hx
        simp only [Prod.mk.injEq, decide_eq_true_eq] at hx
        refine ⟨hx.1, ?_, hx.2.2⟩
        rw [← hx.2.1, decide_eq_true_eq]
      by_cases hk : pr = true ∧ k = .coupled
      · obtain ⟨rfl, rfl⟩ := hk
        have ha := (h.recs.a i).mono hC
        have hr := (h.recs.r i).mono hC
        have hτ := tame_mul ((h.recs.m i).mono hC) (h.pR.t.mono hC)
        have hA : TameOn l {κ ∈ C | ∀ᶠ x in l κ, code T B E rec c i κ x = (true, true, .coupled)} fun κ x =>
            Replay.A_coupled (rec κ x (c κ x i)).a (mass κ x (c κ x i) * (pR κ x).t) (rec κ x (c κ x i)).rStored := by
          unfold Replay.A_coupled
          exact tame_sub (tame_add (.const 1) (tame_mul (tame_mul (.const 2) (tame_ofReal ha)) hr))
            (tame_mul (tame_ofReal hτ) (hr.map_continuous (continuous_pow 2)))
        have hn : TameOn l {κ ∈ C | ∀ᶠ x in l κ, code T B E rec c i κ x = (true, true, .coupled)} fun κ x =>
            ‖Replay.A_coupled (rec κ x (c κ x i)).a (mass κ x (c κ x i) * (pR κ x).t) (rec κ x (c κ x i)).rStored‖ :=
          hA.map_continuous continuous_norm
        -- form of the converted site
        have hform : ∀ κ ∈ {κ ∈ C | ∀ᶠ x in l κ, code T B E rec c i κ x = (true, true, .coupled)}, ∀ᶠ x in l κ,
            ((ini) κ x).curSt.site (c κ x i) =
              preconvertSite (mass κ x (c κ x i) * (T κ x).t) { rec κ x (c κ x i) with rExact := (rec κ x (c κ x i)).rStored } ∧
              (rec κ x (c κ x i)).kind = .coupled ∧ (T κ x).t = (pR κ x).t := fun κ hκ => by
          filter_upwards [hb κ hκ, h.win κ hκ.1] with x h1 h2
          rw [loc_site, ite_eq_left (h1.2.1.2 rfl), ite_eq_left h1.1, ite_eq_left h1.1]
          exact ⟨rfl, h1.2.2, h2.t⟩
        have hkd : ∀ κ x, (rec κ x (c κ x i)).kind = .coupled → ((ini) κ x).curSt.site (c κ x i) =
              preconvertSite (mass κ x (c κ x i) * (T κ x).t) { rec κ x (c κ x i) with rExact := (rec κ x (c κ x i)).rStored } →
              (((ini) κ x).curSt.site (c κ x i)).kind = .auxiliary ∧
              (((ini) κ x).curSt.site (c κ x i)).ℓ =
                ‖Replay.A_coupled (rec κ x (c κ x i)).a (mass κ x (c κ x i) * (T κ x).t) (rec κ x (c κ x i)).rStored‖ := fun κ x h1 h2 => by
          rw [h2]; unfold preconvertSite; rw [ite_eq_left h1]; exact ⟨rfl, rfl⟩
        have hlow : ∀ κ ∈ {κ ∈ C | ∀ᶠ x in l κ, code T B E rec c i κ x = (true, true, .coupled)}, ∃ a > 0, ∀ᶠ x in l κ,
            a ≤ ‖Replay.A_coupled (rec κ x (c κ x i)).a (mass κ x (c κ x i) * (pR κ x).t) (rec κ x (c κ x i)).rStored‖ := fun κ hκ => by
          obtain ⟨a, ha, h1⟩ := h.low 2 hκ.1
          refine ⟨a, ha, ?_⟩
          filter_upwards [h1, hform κ hκ, hb κ hκ, h.entry κ hκ.1] with x h1 h2 h3 h4
          obtain ⟨h5, h6⟩ := hkd κ x h2.2.1 h2.1
          have h7 := (entry_re (ω κ x) h4 h3.1 (by rw [h5]; decide)).2
          unfold sA at h7
          rw [ite_eq_right (by rw [h5]; decide), Complex.ofReal_re, h6, h2.2.2] at h7
          rw [h2.2.2] at h1
          exact h1.trans h7
        have hq := (tame_div hr hA hlow).map_continuous Complex.continuous_re
        have hrr : TameOn l {κ ∈ C | ∀ᶠ x in l κ, code T B E rec c i κ x = (true, true, .coupled)} fun κ x =>
            ‖Replay.A_coupled (rec κ x (c κ x i)).a (mass κ x (c κ x i) * (pR κ x).t) (rec κ x (c κ x i)).rStored‖ ^ 2 *
              ((rec κ x (c κ x i)).rStored /
                Replay.A_coupled (rec κ x (c κ x i)).a (mass κ x (c κ x i) * (pR κ x).t) (rec κ x (c κ x i)).rStored).re :=
          tame_mul (hn.map_continuous (continuous_pow 2)) hq
        have hya : TameOn l {κ ∈ C | ∀ᶠ x in l κ, code T B E rec c i κ x = (true, true, .coupled)} fun κ x =>
            convA (rec κ x (c κ x i)).a (mass κ x (c κ x i) * (pR κ x).t) (rec κ x (c κ x i)).rStored :=
          tame_add ((tame_sub (tame_ofReal ha) (tame_mul (tame_ofReal hτ) hr)).map_continuous Complex.continuous_re) (tame_mul hτ hrr)
        have hyr : TameOn l {κ ∈ C | ∀ᶠ x in l κ, code T B E rec c i κ x = (true, true, .coupled)} fun κ x =>
            convR (rec κ x (c κ x i)).a (mass κ x (c κ x i) * (pR κ x).t) (rec κ x (c κ x i)).rStored :=
          tame_add (tame_ofReal hrr) (tame_mul (tame_ofReal (hr.map_continuous Complex.continuous_im)) (.const _))
        refine (hya.prodMk (hn.prodMk hyr)).congr fun κ hκ => ?_
        filter_upwards [hform κ hκ, hb κ hκ, h.entry κ hκ.1, h.win κ hκ.1, h.box κ hκ.1] with x h2 h3 h4 h5 h6
        obtain ⟨h7, h8⟩ := hkd κ x h2.2.1 h2.1
        have hsl : c κ x i ∈ (T κ x).slotList := by
          have h9 := h3.2.1.2 rfl
          unfold TileConfig.preconvSet at h9
          split_ifs at h9 <;> exact List.mem_toFinset.1 (Finset.mem_inter.1 h9).1
        have hm : mass κ x (c κ x i) = 1 := by
          have h9 := entry_mass (ω κ x) h4 h3.1 hsl (by rw [h7]; decide)
          have h10 : ((ini) κ x).portMass (c κ x i) =
              if c κ x i ∈ ((ini) κ x).curSt.activeSet then (if c κ x i ∈ B κ x then mass κ x (c κ x i) else 0) else 0 := rfl
          rw [h10, ite_eq_left (by simp [GlobalStageState.activeSet, h7]), ite_eq_left h3.1] at h9
          exact h9
        have ht : mass κ x (c κ x i) * (T κ x).t ≠ 0 := by rw [hm, one_mul]; exact (T κ x).t_pos.ne'
        rw [h2.1, ← h2.2.2]
        unfold preconvertSite
        rw [ite_eq_left h2.2.1]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        exact (convR_eq ht).symm
      · refine (((h.recs.a i).mono hC).prodMk (((h.recs.ℓ i).mono hC).prodMk ((h.recs.r i).mono hC))).congr fun κ hκ => ?_
        filter_upwards [hb κ hκ] with x hx
        rw [loc_site]
        by_cases h1 : pr = true
        · have h2 : (rec κ x (c κ x i)).kind ≠ .coupled := fun h' => hk ⟨h1, hx.2.2 ▸ h'⟩
          rw [ite_eq_left (hx.2.1.2 h1), ite_eq_left hx.1, ite_eq_left hx.1]
          unfold preconvertSite
          rw [ite_eq_right h2]
        · rw [ite_eq_right fun h' => h1 (hx.2.1.1 h'), ite_eq_left hx.1]
  have h1 := TameOn.bind (h.stable_code i) (G := fun _ κ x => ((((ini) κ x).curSt.site (c κ x i)).a,
        (((ini) κ x).curSt.site (c κ x i)).ℓ, (((ini) κ x).curSt.site (c κ x i)).rExact)) key
  exact ⟨h1.map_continuous continuous_fst, h1.map_continuous (continuous_fst.comp continuous_snd),
    h1.map_continuous (continuous_snd.comp continuous_snd)⟩

omit [DecidableEq W] in
/-- **The real part of the entering state converges.** -/
theorem TrialW.tame_pullR [∀ κ, NeBot (l κ)] (h : TrialW l C T B E A rec mass sgn ω c p pR t₀) :
    TameR l C fun κ x => pullR (c κ x) ((ini) κ x) := by
  have hk : ∀ i, StableOn l C fun κ x => (((ini) κ x).curSt.site (c κ x i)).kind := fun i =>
    ((h.stable_code i).map kindC).congr fun κ _ => .of_forall fun x => (ini_kind κ x i).symm
  have hm : ∀ i, TameOn l C fun κ x => ((ini) κ x).portMass (c κ x i) := fun i => by
    refine (TameOn.bind (hk i |>.prodMk (h.recs.inB i)) (G := fun q κ x => if q.1 = .terminal then (0 : ℝ) else
      if q.2 = true then mass κ x (c κ x i) else 0) fun q => ?_).congr fun κ _ => .of_forall fun x => ?_
    · exact tame_cond _ (.const _) (tame_cond _ ((h.recs.m i).mono fun κ hκ => hκ.1) (.const _))
    · have h10 : ((ini) κ x).portMass (c κ x i) =
          if c κ x i ∈ ((ini) κ x).curSt.activeSet then (if c κ x i ∈ B κ x then mass κ x (c κ x i) else 0) else 0 := rfl
      rw [h10]
      simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ite_not, decide_eq_true_eq]
  refine ⟨fun i => (h.tame_site i).1, fun i => (h.tame_site i).2.1, fun i => (h.tame_site i).2.2, fun i => ?_, hm, fun _ => .const 0⟩
  refine TameOn.bind (hk i) (G := fun _ κ x => (pullR (c κ x) ((ini) κ x)).sA i) fun k => ?_
  have hC : {κ ∈ C | ∀ᶠ x in l κ, (((ini) κ x).curSt.site (c κ x i)).kind = k} ⊆ C := fun κ hκ => hκ.1
  by_cases h1 : k = .terminal
  · refine (TameOn.const 1).congr fun κ hκ => hκ.2.mono fun x hx => ?_
    exact (ite_eq_left (hx.trans h1)).symm
  have hz : TameOn l {κ ∈ C | ∀ᶠ x in l κ, (((ini) κ x).curSt.site (c κ x i)).kind = k} fun κ x =>
      if k = .coupled then Replay.A_coupled (((ini) κ x).curSt.site (c κ x i)).a (((ini) κ x).portMass (c κ x i) * (pR κ x).t)
        (((ini) κ x).curSt.site (c κ x i)).rExact else (((((ini) κ x).curSt.site (c κ x i)).ℓ : ℝ) : ℂ) := by
    refine tame_cond _ ?_ (tame_ofReal ((h.tame_site i).2.1.mono hC))
    have ha := (h.tame_site i).1.mono hC
    have hr := (h.tame_site i).2.2.mono hC
    unfold Replay.A_coupled
    exact tame_sub (tame_add (.const 1) (tame_mul (tame_mul (.const 2) (tame_ofReal ha)) hr))
      (tame_mul (tame_ofReal (tame_mul ((hm i).mono hC) (h.pR.t.mono hC))) (hr.map_continuous (continuous_pow 2)))
  refine (hz.map (g := cSqrt) fun κ hκ y hy => continuousAt_cSqrt ?_).congr fun κ hκ => ?_
  · obtain ⟨a, ha, h2⟩ := h.low 2 hκ.1
    refine ha.trans_le (ge_of_tendsto ((Complex.continuous_re.tendsto y).comp hy) ?_)
    filter_upwards [h2, hκ.2, h.entry κ hκ.1, h.win κ hκ.1, h.box κ hκ.1] with x h3 h4 h5 h6 h7
    have hB : c κ x i ∈ B κ x := by
      by_contra hn
      refine h1 (h4.symm.trans ?_)
      rw [ini_kind]
      unfold kindC code
      simp [hn]
    have h8 := (entry_re (ω κ x) h5 hB (by rw [h4]; exact h1)).2
    unfold sA at h8
    rw [show (T κ x).t = (pR κ x).t from h6.t] at h8 h3
    refine h3.trans (h8.trans (le_of_eq ?_))
    simp only [h4, Function.comp_apply]
  · filter_upwards [hκ.2, h.win κ hκ.1] with x h4 h6
    unfold pullR
    dsimp only
    have h11 : ¬ (((ini) κ x).curSt.site (c κ x i)).kind = .terminal := by rw [h4]; exact h1
    rw [ite_eq_right h11]
    have h9 : ((ini) κ x).sqrtA (c κ x i) = cSqrt (if (((ini) κ x).curSt.site (c κ x i)).kind = .coupled then
      Replay.A_coupled (((ini) κ x).curSt.site (c κ x i)).a (((ini) κ x).portMass (c κ x i) * (T κ x).t)
        (((ini) κ x).curSt.site (c κ x i)).rExact else (((((ini) κ x).curSt.site (c κ x i)).ℓ : ℝ) : ℂ)) := rfl
    rw [h9, h4, show (T κ x).t = (pR κ x).t from h6.t]

/-! ## Convergence at every step -/

/-- Discrete state of the trial in the chart after `n` steps. -/
def dAt (T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)) (B : ∀ κ x, Finset (Torus3D (H κ x).L)) (E : ℝ → X → ℝ)
    (rec : ∀ κ x, Torus3D (H κ x).L → SiteData) (mass : ∀ κ x, Torus3D (H κ x).L → ℝ) (sgn : ∀ κ x, Torus3D (H κ x).L → Bool)
    (c : ∀ κ x, W ↪ Torus3D (H κ x).L) (p : ℝ → X → TrD W) (n : ℕ) (κ : ℝ) (x : X) : MD W :=
  drun (p κ x) (pullD (p κ x).late (c κ x) (locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)) (p κ x).slots) n

/-- Site data of the trial in the chart after `n` steps. -/
def rAt (T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)) (B : ∀ κ x, Finset (Torus3D (H κ x).L)) (E : ℝ → X → ℝ)
    (rec : ∀ κ x, Torus3D (H κ x).L → SiteData) (mass : ∀ κ x, Torus3D (H κ x).L → ℝ) (sgn : ∀ κ x, Torus3D (H κ x).L → Bool)
    (c : ∀ κ x, W ↪ Torus3D (H κ x).L) (p : ℝ → X → TrD W) (pR : ℝ → X → TrR) (n : ℕ) (κ : ℝ) (x : X) : MR W :=
  rrun (p κ x) (pR κ x) (pullD (p κ x).late (c κ x) (locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)) (p κ x).slots)
    (pullR (c κ x) (locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x))) n

/-- **All site data of the stored trial converge at every step**: the trial is described in the chart by a discrete state which is
eventually constant and by real data which converge. No condition on the tests enters. -/
theorem TrialW.sites [∀ κ, NeBot (l κ)] (h : TrialW l C T B E A rec mass sgn ω c p pR t₀) (n : ℕ) :
    (∀ κ ∈ C, ∀ᶠ x in l κ, RelM (p κ x).late (c κ x) (locRun (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) n (ω κ x))
      (dAt T B E rec mass sgn c p n κ x) (rAt T B E rec mass sgn c p pR n κ x)) ∧
      StableOn l C (dAt T B E rec mass sgn c p n) ∧ TameR l C (rAt T B E rec mass sgn c p pR n) := by
  refine ⟨fun κ hκ => ?_, stable_drun h.p h.stable_pullD n, tame_rrun h.p h.stable_pullD h.pR h.tame_pullR n fun k _ κ hκ => ?_⟩
  · filter_upwards [h.win κ hκ, h.box κ hκ] with x h1 h2
    exact relM_loc h1 h2 (A κ x) n
  · obtain ⟨a, ha, h1⟩ := h.low 5 hκ
    refine ⟨a, ha, ?_⟩
    filter_upwards [h1, h.win κ hκ, h.box κ hκ, h.entry κ hκ] with x h1 h2 h3 h4
    exact (low_of_entry h2 h3 h4 k).mono h1

end Family

end

end Anderson3D.PrefixRule
