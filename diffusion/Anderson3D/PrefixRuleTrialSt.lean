import Anderson3D.PrefixRuleStep1

/-!
# What the records read of a state converges in the chart

* `TameSite l C c st` : along the limit the kinds and the remaining slots are stable in the chart `c`, the site data and the inverse
  converge, all sites off the chart are terminal, and the normalisations of the active sites stay away from `0`;
* `TameSite.A`, `.wMat`, `.hMat`, `.U`, `.H4`, `.S` : then the normalisations, the matrices `W`, `h`, the lags, the fourth row sums and the
  weighted defects converge. Rows of sites which are not active are replaced by `0`;
* `TameSite.tameSt` : and so do the transfer matrix and the weights of the ports (`PrefixLim.TameSt`).
-/

namespace Anderson3D.PrefixRule

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixGreen
open AndersonTools

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W]
variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {s j : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)} {c : ∀ κ x, W ↪ Torus3D (H κ x).L}
  {st : ∀ κ x, TileExecState (P κ x) (H κ x) (T κ x)}

lemma mem_act {L : ℕ} [NeZero L] {st : GlobalStageState L} {z : Torus3D L} : z ∈ st.activeSet ↔ (st.site z).kind ≠ .terminal := by
  simp [GlobalStageState.activeSet]

/-- **The state converges in the chart.** -/
structure TameSite (l : ℝ → Filter X) (C : Set ℝ) (c : ∀ κ x, W ↪ Torus3D (H κ x).L)
    (st : ∀ κ x, TileExecState (P κ x) (H κ x) (T κ x)) : Prop where
  kind : ∀ i, StableOn l C fun κ x => ((st κ x).curSt.site (c κ x i)).kind
  rem : ∀ i, StableOn l C fun κ x => decide (c κ x i ∈ (st κ x).remSlots)
  a : ∀ i, TameOn l C fun κ x => ((st κ x).curSt.site (c κ x i)).a
  ℓ : ∀ i, TameOn l C fun κ x => ((st κ x).curSt.site (c κ x i)).ℓ
  r : ∀ i, TameOn l C fun κ x => ((st κ x).curSt.site (c κ x i)).rExact
  m : ∀ i, TameOn l C fun κ x => (st κ x).portMass (c κ x i)
  sA : ∀ i, TameOn l C fun κ x => if ((st κ x).curSt.site (c κ x i)).kind = .terminal then (1 : ℂ) else (st κ x).sqrtA (c κ x i)
  G : ∀ i k, TameOn l C fun κ x => (st κ x).fullG (c κ x i) (c κ x k)
  t : TameOn l C fun κ x => (T κ x).t
  w : TameOn l C fun κ x => (P κ x).w
  q : TameOn l C fun κ x => (P κ x).q
  off : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ z, z ∉ Set.range (c κ x) → ((st κ x).curSt.site z).kind = .terminal
  low : ∀ κ ∈ C, ∃ b > 0, ∀ᶠ x in l κ, ∀ i, ((st κ x).curSt.site (c κ x i)).kind ≠ .terminal →
    b ≤ ‖tileSiteA (T κ x) (st κ x) (c κ x i)‖ ∧
      (((st κ x).curSt.site (c κ x i)).kind ≠ .coupled → b ≤ ((st κ x).curSt.site (c κ x i)).ℓ)
  mass : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ i, ((st κ x).curSt.site (c κ x i)).kind ≠ .terminal → 0 < (st κ x).portMass (c κ x i)

omit [Fintype W] [DecidableEq W] in
lemma TameSite.mono (h : TameSite l C c st) (hC : C' ⊆ C) : TameSite l C' c st :=
  ⟨fun i => (h.kind i).mono hC, fun i => (h.rem i).mono hC, fun i => (h.a i).mono hC, fun i => (h.ℓ i).mono hC,
    fun i => (h.r i).mono hC, fun i => (h.m i).mono hC, fun i => (h.sA i).mono hC, fun i k => (h.G i k).mono hC, h.t.mono hC,
    h.w.mono hC, h.q.mono hC, fun κ hκ => h.off κ (hC hκ), fun κ hκ => h.low κ (hC hκ), fun κ hκ => h.mass κ (hC hκ)⟩

/-- `W` on the active sites. -/
def W0 {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l) (st : TileExecState P H T) (i k : Torus3D H.L) : ℂ :=
  if i ∈ st.curSt.activeSet ∧ k ∈ st.curSt.activeSet then tilePhysW T st i k else 0

/-- Lags on the active sites. -/
def U0 {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l) (st : TileExecState P H T) (i : Torus3D H.L) : ℂ :=
  if i ∈ st.curSt.activeSet then tileDiagU T st i else 0

lemma physH_W0 {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l) (st : TileExecState P H T)
    (i k : Torus3D H.L) : tilePhysH T st i k = (Real.sqrt T.t : ℂ) * W0 T st i k := by
  unfold tilePhysH W0
  split_ifs
  · rfl
  · rw [mul_zero]

omit [Fintype W] [DecidableEq W] in
lemma tame_Ac {a τ : ℝ → X → ℝ} {r : ℝ → X → ℂ} (ha : TameOn l C a) (hτ : TameOn l C τ) (hr : TameOn l C r) :
    TameOn l C fun κ x => Replay.A_coupled (a κ x) (τ κ x) (r κ x) := by
  unfold Replay.A_coupled
  exact tame_sub (tame_add (.const 1) (tame_mul (tame_mul (.const 2) (tame_ofReal ha)) hr))
    (tame_mul (tame_ofReal hτ) (hr.map_continuous (continuous_pow 2)))

omit [Fintype W] [DecidableEq W] in
/-- **Normalisations.** -/
lemma TameSite.A (h : TameSite l C c st) (i : W) : TameOn l C fun κ x => tileSiteA (T κ x) (st κ x) (c κ x i) := by
  refine TameOn.bind (h.kind i) (G := fun k κ x => if k = .coupled then Replay.A_coupled ((st κ x).curSt.site (c κ x i)).a
    ((st κ x).portMass (c κ x i) * (T κ x).t) ((st κ x).curSt.site (c κ x i)).rExact else
      (((st κ x).curSt.site (c κ x i)).ℓ : ℂ)) fun k => TameOn.mono ?_ fun κ hκ => hκ.1
  exact tame_cond _ (tame_Ac (h.a i) (tame_mul (h.m i) h.t) (h.r i)) (tame_ofReal (h.ℓ i))

omit [Fintype W] in
/-- **The matrix `W`.** -/
lemma TameSite.wMat (h : TameSite l C c st) (i k : W) : TameOn l C fun κ x => W0 (T κ x) (st κ x) (c κ x i) (c κ x k) := by
  refine (TameOn.bind ((h.kind i).prodMk (h.kind k)) (G := fun q κ x => if q.1 ≠ .terminal ∧ q.2 ≠ .terminal then
    (if ((st κ x).curSt.site (c κ x i)).kind = .terminal then (1 : ℂ) else (st κ x).sqrtA (c κ x i)) *
      (st κ x).fullG (c κ x i) (c κ x k) *
      (if ((st κ x).curSt.site (c κ x k)).kind = .terminal then (1 : ℂ) else (st κ x).sqrtA (c κ x k)) -
      (if i = k ∧ q.1 = .coupled then ((st κ x).curSt.site (c κ x i)).rExact else 0) else 0) fun q =>
        TameOn.mono ?_ fun κ hκ => hκ.1).congr fun κ _ => .of_forall fun x => ?_
  · exact tame_cond _ (tame_sub (tame_mul (tame_mul (h.sA i) (h.G i k)) (h.sA k)) (tame_cond _ (h.r i) (.const 0))) (.const 0)
  · dsimp only
    unfold W0 tilePhysW TrialUpdates.physW
    simp only [mem_act, (c κ x).injective.eq_iff, decide_eq_true_eq]
    by_cases h1 : ((st κ x).curSt.site (c κ x i)).kind ≠ .terminal ∧ ((st κ x).curSt.site (c κ x k)).kind ≠ .terminal
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h1.1, ite_eq_right h1.2]
    · rw [ite_eq_right h1, ite_eq_right h1]

omit [Fintype W] in
/-- **The matrix `h`.** -/
lemma TameSite.hMat (h : TameSite l C c st) (i k : W) : TameOn l C fun κ x => tilePhysH (T κ x) (st κ x) (c κ x i) (c κ x k) :=
  (tame_mul (tame_ofReal (h.t.map_continuous Real.continuous_sqrt)) (h.wMat i k)).congr fun _ _ => .of_forall fun _ =>
    (physH_W0 _ _ _ _).symm

omit [Fintype W] [DecidableEq W] in
/-- **The lags.** -/
lemma TameSite.U [∀ κ, NeBot (l κ)] (h : TameSite l C c st) (i : W) : TameOn l C fun κ x => U0 (T κ x) (st κ x) (c κ x i) := by
  refine (TameOn.bind (h.kind i) (G := fun q κ x => match q with
    | .terminal => 0
    | .coupled => Replay.A_coupled ((st κ x).curSt.site (c κ x i)).a ((st κ x).portMass (c κ x i) * (T κ x).t)
        ((st κ x).curSt.site (c κ x i)).rExact * (st κ x).fullG (c κ x i) (c κ x i) - ((st κ x).curSt.site (c κ x i)).rExact
    | .auxiliary => (((st κ x).curSt.site (c κ x i)).ℓ : ℂ) * (st κ x).fullG (c κ x i) (c κ x i) -
        ((st κ x).curSt.site (c κ x i)).rExact / (((st κ x).curSt.site (c κ x i)).ℓ : ℂ)) fun q => ?_).congr
        fun κ _ => .of_forall fun x => ?_
  · have hC : {κ ∈ C | ∀ᶠ x in l κ, ((st κ x).curSt.site (c κ x i)).kind = q} ⊆ C := fun κ hκ => hκ.1
    cases q with
    | terminal => exact .const 0
    | coupled => exact (tame_sub (tame_mul (tame_Ac (h.a i) (tame_mul (h.m i) h.t) (h.r i)) (h.G i i)) (h.r i)).mono hC
    | auxiliary =>
      refine tame_sub ((tame_mul (tame_ofReal (h.ℓ i)) (h.G i i)).mono hC) (tame_div ((h.r i).mono hC)
        ((tame_ofReal (h.ℓ i)).mono hC) fun κ hκ => ?_)
      obtain ⟨b, hb, h1⟩ := h.low κ hκ.1
      refine ⟨b, hb, ?_⟩
      filter_upwards [h1, hκ.2] with x h2 h3
      rw [Complex.norm_real]
      exact ((h2 i (by rw [h3]; decide)).2 (by rw [h3]; decide)).trans (le_abs_self _)
  · unfold U0 tileDiagU Replay.U_coupled Replay.U_aux
    simp only [mem_act]
    cases hk : ((st κ x).curSt.site (c κ x i)).kind <;> simp

omit [DecidableEq W] in
/-- A sum over the torus which lives on the chart. -/
lemma sum_chart {L : ℕ} [NeZero L] {A : Type*} [AddCommMonoid A] (c : W ↪ Torus3D L) {f : Torus3D L → A}
    (hf : ∀ z, z ∉ Set.range c → f z = 0) : ∑ z, f z = ∑ i, f (c i) :=
  (Fintype.sum_of_injective c c.injective _ _ hf fun _ => rfl).symm

omit [Fintype W] in
lemma TameSite.offD (h : TameSite l C c st) (i k : W) :
    TameOn l C fun κ x => TrialUpdates.offDiagF (tilePhysH (T κ x) (st κ x)) (c κ x i) (c κ x k) := by
  refine (tame_cond (i = k) (.const 0) (((h.hMat i k).map_continuous continuous_norm).map_continuous (continuous_pow 2))).congr
    fun κ _ => .of_forall fun x => ?_
  unfold TrialUpdates.offDiagF
  simp only [(c κ x).injective.eq_iff]

omit [Fintype W] [DecidableEq W] in
lemma offD_off {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T}
    {z : Torus3D H.L} (hz : (st.curSt.site z).kind = .terminal) (y : Torus3D H.L) : TrialUpdates.offDiagF (tilePhysH T st) y z = 0 := by
  have h1 : tilePhysH T st y z = 0 := ite_eq_right fun h => (mem_act.1 h.2) hz
  unfold TrialUpdates.offDiagF
  rw [h1]
  simp

/-- **Fourth row sums.** -/
lemma TameSite.H4 (h : TameSite l C c st) (i : W) :
    TameOn l C fun κ x => TrialUpdates.rowFourthSumH (tilePhysH (T κ x) (st κ x)) (c κ x i) := by
  refine (tame_sum Finset.univ fun k => (h.offD i k).map_continuous (continuous_pow 2)).congr fun κ hκ => (h.off κ hκ).mono fun x hx => ?_
  unfold TrialUpdates.rowFourthSumH
  refine (sum_chart (c κ x) (f := fun z => TrialUpdates.offDiagF (tilePhysH (T κ x) (st κ x)) (c κ x i) z ^ 2) fun z hz => ?_).symm
  rw [offD_off (hx z hz)]; simp

/-- **Weighted defects.** -/
lemma TameSite.S [∀ κ, NeBot (l κ)] (h : TameSite l C c st) (i : W) :
    TameOn l C fun κ x => TrialUpdates.weightedDefectS (tilePhysH (T κ x) (st κ x)) (tileDiagU (T κ x) (st κ x)) (c κ x i) := by
  refine (tame_sum Finset.univ fun k => tame_mul (h.offD i k)
    (((h.U k).map_continuous continuous_norm).map_continuous (continuous_pow 2))).congr fun κ hκ => (h.off κ hκ).mono fun x hx => ?_
  unfold TrialUpdates.weightedDefectS
  rw [sum_chart (c κ x) fun z hz => by rw [offD_off (hx z hz), zero_mul]]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : ((st κ x).curSt.site (c κ x k)).kind = .terminal
  · rw [offD_off hk, zero_mul, zero_mul]
  · unfold U0; rw [ite_eq_left (mem_act.2 hk)]

/-! ## Ports -/

/-- Mass of a port as a function of finitely much data. -/
def massK (k : SiteKind) (rm β : Bool) (w q m : ℝ) : ℝ :=
  if k = .terminal then 0 else if rm = true then if β = true then w else q else if β = true then 0 else m

lemma massAt_eq {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} (st : TileExecState P H T)
    (z : Torus3D H.L) (β : Bool) :
    massAt st z β = massK (st.curSt.site z).kind (decide (z ∈ st.remSlots)) β P.w P.q (st.portMass z) := by
  unfold massAt massK
  simp only [mem_act, not_not, decide_eq_true_eq]

omit [Fintype W] [DecidableEq W] in
lemma TameSite.massAt (h : TameSite l C c st) (i : W) (β : Bool) : TameOn l C fun κ x => massAt (st κ x) (c κ x i) β := by
  refine (TameOn.bind ((h.kind i).prodMk (h.rem i)) (G := fun q κ x => massK q.1 q.2 β (P κ x).w (P κ x).q ((st κ x).portMass (c κ x i)))
    fun q => TameOn.mono ?_ fun κ hκ => hκ.1).congr fun κ _ => .of_forall fun x => (massAt_eq _ _ _).symm
  unfold massK
  exact tame_cond _ (.const 0) (tame_cond _ (tame_cond _ h.w h.q) (tame_cond _ (.const 0) (h.m i)))

omit [Fintype W] [DecidableEq W] in
lemma TameSite.massPos (h : TameSite l C c st) (i : W) (β : Bool) :
    StableOn l C fun κ x => decide (0 < PrefixGreen.massAt (st κ x) (c κ x i) β) := by
  refine (((h.kind i).prodMk (h.rem i)).map fun q => decide (q.1 ≠ .terminal ∧ (q.2 = true ∨ β = false))).congr fun κ hκ => ?_
  filter_upwards [h.mass κ hκ] with x hx
  refine decide_eq_decide.2 ?_
  rw [massAt_eq]
  unfold massK
  by_cases h1 : ((st κ x).curSt.site (c κ x i)).kind = .terminal
  · simp [h1]
  · have h2 := hx i h1
    have h3 := (P κ x).hq0
    have h4 := (P κ x).hw_pos
    cases β <;> by_cases h5 : c κ x i ∈ (st κ x).remSlots <;> simp [h1, h2, h3, h4, h5]

omit [Fintype W] in
/-- **The transfer matrix and the weights of the ports converge.** `g` is the position of a port. -/
theorem TameSite.tameSt [∀ κ, NeBot (l κ)] (h : TameSite l C c st) {ι : Type*} [Finite ι] (g : ι → W) (bit : ι → Bool) :
    TameSt l C (fun κ x a => c κ x (g a)) bit st := by
  have hq : Continuous TrialUpdates.qrt := Real.continuous_sqrt.comp Real.continuous_sqrt
  refine ⟨?_, ?_, StableOn.pi fun a => h.massPos (g a) (bit a)⟩
  · refine TameOn.pi fun a => TameOn.pi fun b => ?_
    exact tame_mul (tame_ofReal (tame_mul ((h.massAt (g a) (bit a)).map_continuous hq) ((h.massAt (g b) (bit b)).map_continuous hq)))
      (h.hMat (g a) (g b))
  · refine TameOn.pi fun a => ?_
    refine (TameOn.bind (h.kind (g a)) (G := fun k κ x => if k = .terminal then (0 : ℝ) else
      Real.sqrt (PrefixGreen.massAt (st κ x) (c κ x (g a)) (bit a)) * (((st κ x).curSt.site (c κ x (g a))).rExact.im /
        ‖tileSiteA (T κ x) (st κ x) (c κ x (g a))‖)) fun k => ?_).congr fun κ _ => .of_forall fun x => ?_
    · have hC : {κ ∈ C | ∀ᶠ x in l κ, ((st κ x).curSt.site (c κ x (g a))).kind = k} ⊆ C := fun κ hκ => hκ.1
      by_cases hk : k = .terminal
      · simp only [ite_eq_left hk]; exact .const 0
      simp only [ite_eq_right hk]
      have h1 := (h.r (g a)).map_continuous Complex.continuous_im
      have h2 := (h.A (g a)).map_continuous continuous_norm
      refine tame_mul (((h.massAt (g a) (bit a)).map_continuous Real.continuous_sqrt).mono hC)
        (((h1.prodMk h2).mono hC).map (g := fun p : ℝ × ℝ => p.1 / p.2) fun κ hκ y hy => ?_)
      obtain ⟨b, hb, h3⟩ := h.low κ hκ.1
      refine continuousAt_fst.div continuousAt_snd ?_
      have h4 : b ≤ y.2 := ge_of_tendsto ((continuous_snd.tendsto y).comp hy) (by
        filter_upwards [h3, hκ.2] with x h5 h6
        exact (h5 (g a) (by rw [h6]; exact hk)).1)
      exact (hb.trans_le h4).ne'
    · unfold pAt TrialUpdates.portP TrialUpdates.pSite
      dsimp only
      by_cases hk : ((st κ x).curSt.site (c κ x (g a))).kind = .terminal
      · rw [ite_eq_left hk, massAt_eq]
        unfold massK
        rw [ite_eq_left hk, Real.sqrt_zero, zero_mul]
      · rw [ite_eq_right hk]

end

end Anderson3D.PrefixRule
