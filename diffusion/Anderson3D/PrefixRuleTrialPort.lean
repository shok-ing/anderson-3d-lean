import Anderson3D.PrefixRuleTrialDiv
import Anderson3D.DiffuDel

/-!
# The three port tests of a stored trial converge

* `delW`, `stepDel_model` : the ports deleted by a step, read in the window. They are a function of the discrete parameters, the discrete
  state and of the set of ports with mass;
* `TrialX.stable_del` : hence the deleted set of every step is stable;
* `tameOn_testsK` : `PrefixGreen.tameOn_tests` for horizons and tiles which depend on the factor too;
* `TrialX.tame_ports` : the norms of `recJ`, `recL` and `recLN` after `n` steps converge, if the tests hold before the step `n`.
-/

namespace Anderson3D.PrefixRule

open Set Filter Topology Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixGreen
open Anderson3D.GapLoc Anderson3D.GapTrans Anderson3D.AugSweep Anderson3D.GapAL
open AndersonTools
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## The deleted ports in the window -/

section Model

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The ports which the next step deletes; `b i β` : the port `β` at `i` has mass. -/
def delW (p : TrD W) (d : MD W) (b : W → Bool → Bool) : Option (W → Bool → Bool) :=
  match (ev p d).1 with
  | .none => none
  | .quiet => none
  | .abort => none
  | .aux x _ => some fun i β => decide (i = x ∧ β = true)
  | .flip x _ => some fun i β => decide (i = x ∧ β = true)
  | .casc Z _ _ => some fun i β => decide (i ∈ Z) && b i β

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- **The deleted ports of a step are those of the model.** -/
theorem stepDel_model {ω : TileOmega P H T} {c : W ↪ Torus3D H.L} {p : TrD W} {pR : TrR} (hp : InWin T ω c p pR)
    {st : TileExecState P H T} {d : MD W} {ρ : MR W} (h : RelM p.late c st d ρ) :
    (stepDel T ω st).map (fun D i β => D (c i) β) = delW p d fun i β => decide (0 < massAt st (c i) β) := by
  have hel := h.elig
  have hinj : ∀ i j, c i = c j ↔ i = j := fun i j => c.injective.eq_iff
  unfold stepDel delW ev
  by_cases hk : st.stepIdx < T.numSlots
  swap
  · have hk' : ¬ d.idx < p.N := by rw [← h.idx, ← hp.N]; exact hk
    rw [dite_eq_right hk, ite_eq_right hk']
    rfl
  have hk' : d.idx < p.N := by rw [← h.idx, ← hp.N]; exact hk
  rw [dite_eq_left hk, ite_eq_left hk']
  by_cases h1 : st.stopped = true
  · rw [ite_eq_left h1, ite_eq_left (h.stop ▸ h1)]
    rfl
  rw [ite_eq_right h1, ite_eq_right (h.stop ▸ h1)]
  dsimp only
  have hdr : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val = p.draw d.idx := by rw [hp.draw, h.idx]
  by_cases h2 : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
  swap
  · have h2' : ¬ p.draw d.idx < d.rem.length := by rw [← hdr]; rwa [h.rem, List.length_map] at h2
    rw [dite_eq_right h2, dite_eq_right h2']
    rfl
  have h2' : p.draw d.idx < d.rem.length := by rw [← hdr]; rwa [h.rem, List.length_map] at h2
  rw [dite_eq_left h2, dite_eq_left h2']
  obtain ⟨x, hx⟩ : ∃ x, x = d.rem[p.draw d.idx] := ⟨_, rfl⟩
  have hx' : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'h2 = c x := by
    rw [hx]
    simp only [h.rem, hdr, List.getElem_map]
  rw [hx', ← hx]
  have hslot : (some fun (i : Torus3D H.L) (β : Bool) => decide (i = c x ∧ β = true)).map (fun D i β => D (c i) β) =
      some fun (i : W) (β : Bool) => decide (i = x ∧ β = true) := by
    simp only [Option.map_some, hinj]
  by_cases h3 : (st.curSt.site (c x)).kind = .terminal
  · rw [ite_eq_left h3, ite_eq_left (h.kind x ▸ h3)]
    rfl
  have h3' : ¬ d.kind x = .terminal := h.kind x ▸ h3
  rw [ite_eq_right h3, ite_eq_right h3']
  by_cases h4 : (st.curSt.site (c x)).kind = .auxiliary ∨ T.allAux = true
  · have h4' : d.kind x = .auxiliary ∨ p.allAux = true := by rwa [h.kind, hp.allAux] at h4
    rw [ite_eq_left h4, ite_eq_left h4']
    exact hslot
  have h4' : ¬ (d.kind x = .auxiliary ∨ p.allAux = true) := by rwa [h.kind, hp.allAux] at h4
  rw [ite_eq_right h4, ite_eq_right h4']
  by_cases h5 : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (c x) = true
  · have h5' : p.late = true ∧ p.flip x = true := ⟨hp.late.2 ⟨h5.1, h5.2.1⟩, hp.flip x ▸ h5.2.2⟩
    rw [ite_eq_left h5, ite_eq_left h5']
    have hcs := relC_cas (c := c) hp.dist p.bcap p.rad (el := d.elig) (sv := st.savedSign) (fin := omegaFinalSign T st.savedSign ω)
      (rev := p.fin) (fun i => by rw [hp.fin]; cases st.savedSign (c i) <;> cases p.fin i <;> decide) x
    rw [← hel, ← hp.bcap, ← hp.rad] at hcs
    rw [← hp.bcap, ← hp.rad]
    set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω) (c x)
    set cw := casW p.dist T.B_cap T.R0 d.elig p.fin x
    by_cases h6 : cs.aborted = true
    · rw [ite_eq_left h6, ite_eq_left (hcs.aborted ▸ h6)]
      rfl
    rw [ite_eq_right h6, ite_eq_right (hcs.aborted ▸ h6)]
    have hQ : ∀ i, c i ∈ cs.queried ↔ i ∈ cw.queried := fun i => by rw [hcs.queried, Finset.mem_map' c]
    simp only [Option.map_some, hQ, Bool.decide_and]
  · have h5' : ¬ (p.late = true ∧ p.flip x = true) := fun h' => h5 ⟨(hp.late.1 h'.1).1, (hp.late.1 h'.1).2, (hp.flip x).trans h'.2⟩
    rw [ite_eq_right h5, ite_eq_right h5']
    exact hslot

end Model

/-! ## The tests, with everything depending on the factor -/

section Tests

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {s j : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)} {B : Finset Site3D} {c : ∀ κ x, Torus3D (H κ x).L}

/-- **If the records are tame in the chart of a fixed shape, so are the three tests.** The limit of the clocks takes countably many
values. -/
theorem tameOn_testsK [∀ κ, NeBot (l κ)] (hL : ∀ κ ∈ C, Tendsto (fun x => (H κ x).L) (l κ) atTop) {b₀ : ℝ → ℝ} (hc : (b₀ '' C).Countable)
    (hb : ∀ κ ∈ C, 0 < b₀ κ ∧ Tendsto (fun x => (H κ x).clock 0 * (T κ x).t) (l κ) (𝓝 (b₀ κ)))
    {st : ∀ κ x, TileExecState (P κ x) (H κ x) (T κ x)} {J R : ℝ → X → Matrix (ShapePort B) (ShapePort B) ℂ}
    (hch : ∀ κ ∈ C, ∀ᶠ x in l κ, InChart (T κ x) (st κ x) B (c κ x) (J κ x) (R κ x))
    (hJ : TameOn l C J) (hR : TameOn l C R)
    (hN : ∀ κ ∈ C, ∀ᶠ x in l κ, (R κ x)ᴴ = R κ x ∧ R κ x *ᵥ (fun _ => 1) = 0) :
    TameOn l C (fun κ x => ‖(st κ x).recJ‖) ∧ TameOn l C (fun κ x => ‖(st κ x).recL‖) ∧
      TameOn l C fun κ x => ‖recLN (T κ x) (st κ x)‖ := by
  obtain ⟨E, Y, hE, hY, h⟩ := hJ.prodMk hR
  have key : ∀ κ ∈ C, κ ∉ E → ∃ y ∈ Y, Tendsto (fun x => ‖(st κ x).recJ‖) (l κ) (𝓝 ‖y.1‖) ∧
      Tendsto (fun x => ‖(st κ x).recL‖) (l κ) (𝓝 (eneNorm B (b₀ κ)⁻¹ y.2)) ∧
      Tendsto (fun x => ‖recLN (T κ x) (st κ x)‖) (l κ) (𝓝 (greenNorm B (b₀ κ) y.2)) := fun κ hκ hn => by
    obtain ⟨y, hy, ht⟩ := h κ hκ hn
    refine ⟨y, hy, ?_⟩
    have htJ : Tendsto (J κ) (l κ) (𝓝 y.1) := (continuous_fst.tendsto y).comp ht
    have htR : Tendsto (R κ) (l κ) (𝓝 y.2) := (continuous_snd.tendsto y).comp ht
    refine tests_tendsto (hL κ hκ) (hb κ hκ).1 (hb κ hκ).2 (hch κ hκ) htJ htR ?_ ?_
    · exact tendsto_nhds_unique_of_eventuallyEq
        (((Continuous.matrix_conjTranspose continuous_id).tendsto y.2).comp htR) htR
        ((hN κ hκ).mono fun x h => h.1)
    · exact tendsto_nhds_unique_of_eventuallyEq
        (((Continuous.matrix_mulVec continuous_id continuous_const).tendsto y.2).comp htR)
        (tendsto_const_nhds (x := (0 : ShapePort B → ℂ))) ((hN κ hκ).mono fun x h => h.2)
  refine ⟨⟨E, (fun y => ‖y.1‖) '' Y, hE, hY.image _, fun κ hκ hn => ?_⟩,
    ⟨E, (fun z : ℝ × _ => eneNorm B z.1⁻¹ z.2.2) '' ((b₀ '' C) ×ˢ Y), hE, (hc.prod hY).image _, fun κ hκ hn => ?_⟩,
    ⟨E, (fun z : ℝ × _ => greenNorm B z.1 z.2.2) '' ((b₀ '' C) ×ˢ Y), hE, (hc.prod hY).image _, fun κ hκ hn => ?_⟩⟩
  · obtain ⟨y, hy, h1, -, -⟩ := key κ hκ hn; exact ⟨_, mem_image_of_mem _ hy, h1⟩
  · obtain ⟨y, hy, -, h1, -⟩ := key κ hκ hn
    exact ⟨_, ⟨(b₀ κ, y), ⟨mem_image_of_mem _ hκ, hy⟩, rfl⟩, h1⟩
  · obtain ⟨y, hy, -, -, h1⟩ := key κ hκ hn
    exact ⟨_, ⟨(b₀ κ, y), ⟨mem_image_of_mem _ hκ, hy⟩, rfl⟩, h1⟩

end Tests

/-! ## The trial along the limit -/

variable {W : Type*} [Fintype W] [DecidableEq W]
variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {s j : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)} {B : ∀ κ x, Finset (Torus3D (H κ x).L)}
  {E A : ℝ → X → ℝ} {rec : ∀ κ x, Torus3D (H κ x).L → SiteData} {mass : ∀ κ x, Torus3D (H κ x).L → ℝ}
  {sgn : ∀ κ x, Torus3D (H κ x).L → Bool} {ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)} {c : ∀ κ x, W ↪ Torus3D (H κ x).L}
  {p : ℝ → X → TrD W} {pR : ℝ → X → TrR} {t₀ : ℝ → ℝ}

/-- State of the trial after `n` steps. -/
local notation "run" => fun n κ x => locRun (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) n (ω κ x)

/-- **The deleted set of the step `n` is stable**, in every chart of ports whose sites are sites of the window. -/
theorem TrialX.stable_del [∀ κ, NeBot (l κ)] (h : TrialX l C T B E A rec mass sgn ω c p pR t₀) (hC : C ⊆ Iic 1) (n : ℕ)
    (hg : ∀ κ ∈ C, ∀ᶠ x in l κ, DivGood T B E A rec mass sgn ω n κ x) {ι : Type*} [Fintype ι] {site : ∀ κ x, ι → Torus3D (H κ x).L}
    (g : ι → W) (hs : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ a, c κ x (g a) = site κ x a) (bit : ι → Bool) :
    StableOn l C (delC site bit fun κ x => stepDel (T κ x) (ω κ x) ((run) n κ x)) := by
  obtain ⟨h1, h2, -⟩ := h.base.sites n
  have hm : StableOn l C fun κ x (z : W × Bool) => decide (0 < massAt ((run) n κ x) (c κ x z.1) z.2) :=
    StableOn.pi fun z => (h.tame_run hC n hg).massPos z.1 z.2
  refine (((h.base.p.prodMk h2).prodMk hm).map fun q => (delW q.1.1 q.1.2 fun i β => q.2 (i, β)).map
    fun D => Finset.univ.filter fun a => D (g a) (bit a) = true).congr fun κ hκ => ?_
  filter_upwards [h1 κ hκ, h.base.win κ hκ, hs κ hκ] with x h3 h4 h5
  rw [← stepDel_model h4 h3, Option.map_map]
  unfold delC
  refine congrArg (fun f => Option.map f _) (funext fun D => ?_)
  simp only [Function.comp_apply, selC, h5]

/-- **The three port tests after `n` steps converge**, if the divisor tests hold up to `n` and all tests before the step `n`.
`Bs` : the shape of `Q_0`, `gw` : its sites in the window. -/
theorem TrialX.tame_ports [∀ κ, NeBot (l κ)] (h : TrialX l C T B E A rec mass sgn ω c p pR t₀) (hC : C ⊆ Icc (15 / 16) 1)
    {Bs : Finset Site3D} {c₀ : ∀ κ x, Torus3D (H κ x).L} (gw : {v // v ∈ Bs} → W)
    (hQ : ∀ κ ∈ C, ∀ᶠ x in l κ, (T κ x).Q_0 = Bs.image (fun v => c₀ κ x + red (H κ x).L v) ∧
      Set.InjOn (fun v => c₀ κ x + red (H κ x).L v) (Bs : Set Site3D))
    (hgw : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ v, c κ x (gw v) = c₀ κ x + red (H κ x).L v)
    {b₀ : ℝ → ℝ} (hc : (b₀ '' C).Countable)
    (hb : ∀ κ ∈ C, 0 < b₀ κ ∧ Tendsto (fun x => (H κ x).clock 0 * (T κ x).t) (l κ) (𝓝 (b₀ κ)))
    (n : ℕ) (hg : ∀ κ ∈ C, ∀ᶠ x in l κ, DivGood T B E A rec mass sgn ω n κ x)
    (hp : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ i < n, PassTo (T κ x) (T κ x).t⁻¹ (A κ x) (1 / κ) (1 / (2 * κ)) (1 / (2 * κ))
      (locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)) (fun m => (run) m κ x) i) :
    TameOn l C (fun κ x => ‖((run) n κ x).recJ‖) ∧ TameOn l C (fun κ x => ‖((run) n κ x).recL‖) ∧
      TameOn l C fun κ x => ‖recLN (T κ x) ((run) n κ x)‖ := by
  have hC1 : C ⊆ Iic 1 := fun κ hκ => (hC hκ).2
  have hgi : ∀ i ≤ n, ∀ κ ∈ C, ∀ᶠ x in l κ, DivGood T B E A rec mass sgn ω i κ x := fun i hi κ hκ =>
    (hg κ hκ).mono fun x hx => ⟨hi.trans hx.1, alarm_before (ω κ x) hi hx.2.1, fun k hk => hx.2.2 k (hk.trans hi)⟩
  have hsite : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ a : ShapePort Bs, c κ x (gw a.1) = shSite c₀ κ x a := fun κ hκ =>
    (hgw κ hκ).mono fun x hx a => hx a.1
  have hrec := tame_shape (B := Bs) (c := c₀) (B₀ := B) (E := E) (A := A) (rec := rec) (mass := mass) (sgn := sgn) (ω := ω) n
    (fun i hi => ?_) (fun i hi => ?_) hQ h.base.t fun κ hκ => ?_
  · have hn : ∀ κ ∈ C, ∀ᶠ x in l κ, 3 ≤ (H κ x).L ∧ ∀ v ∈ Bs, ∀ v' ∈ Bs, ∀ a, 2 * (v a - v' a).natAbs ≤ (H κ x).L := fun κ hκ => by
      let N : ℕ := ∑ v ∈ Bs, ∑ v' ∈ Bs, ∑ a, 2 * (v a - v' a).natAbs
      filter_upwards [(h.L_top κ hκ).eventually_ge_atTop (max 3 N)] with x hx
      refine ⟨(le_max_left _ _).trans hx, fun v hv v' hv' a => le_trans ?_ ((le_max_right _ _).trans hx)⟩
      calc 2 * (v a - v' a).natAbs ≤ ∑ a, 2 * (v a - v' a).natAbs :=
            Finset.single_le_sum (f := fun a => 2 * (v a - v' a).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        _ ≤ ∑ v' ∈ Bs, ∑ a, 2 * (v a - v' a).natAbs :=
            Finset.single_le_sum (f := fun v' : Site3D => ∑ a, 2 * (v a - v' a).natAbs) (fun _ _ => Nat.zero_le _) hv'
        _ ≤ N := Finset.single_le_sum (f := fun v : Site3D => ∑ v' ∈ Bs, ∑ a, 2 * (v a - v' a).natAbs) (fun _ _ => Nat.zero_le _) hv
    refine tameOn_testsK (B := Bs) (c := c₀) h.L_top hc hb (fun κ hκ => ?_) hrec.1 hrec.2 fun κ hκ => ?_
    · filter_upwards [hQ κ hκ, hn κ hκ] with x h1 h2
      exact locRun_inChart _ _ _ _ _ _ _ h1.1 h1.2 h2.2 n
    · filter_upwards [hQ κ hκ, hn κ hκ] with x h1 h2
      exact shapeR_symm _ _ _ _ _ _ _ h2.1 h1.1 h1.2 h2.2 n
  · have h1 := (h.tame_run hC1 i (hgi i hi)).tameSt (fun a : ShapePort Bs => gw a.1) fun a => a.2
    refine ⟨h1.t.congr fun κ hκ => ?_, h1.p.congr fun κ hκ => ?_, h1.m.congr fun κ hκ => ?_⟩ <;>
    · filter_upwards [hsite κ hκ] with x hx
      rw [siteRun_eq, ← funext hx]
      rfl
  · refine (h.stable_del hC1 i (hgi i hi.le) (site := shSite c₀) (fun a : ShapePort Bs => gw a.1) hsite fun a => a.2).congr
      fun κ _ => .of_forall fun x => ?_
    unfold delC
    dsimp only
    rw [siteRun_eq, stepDel_forget]
  · have hk := (hC hκ).1
    have hk0 : 0 < κ := by linarith
    filter_upwards [h.base.entry κ hκ, hp κ hκ, hg κ hκ] with x h1 h2 h3 i hi D hD
    refine h1.stepBlk ?_ ?_ ?_ (ω κ x) (hi.trans_le h3.1) (h2 i hi) hD
    · rw [div_le_iff₀ hk0]; linarith
    · rw [div_le_iff₀ (by linarith)]; linarith
    · rw [div_le_iff₀ (by linarith)]; linarith

end

end Anderson3D.PrefixRule
