import Anderson3D.PrefixClearShape
import Anderson3D.PrefixClearNums
import Anderson3D.PrefixLimState
import Anderson3D.PrefixRuleSign
import Anderson3D.GapBIn4

/-!
# The heat context of an anchor along the limit

* `Good G`, `resF` : a family restricted to its good points. The filters are the same, so stable and tame quantities stay so in both
  directions. On the good points the hypotheses hold for all members and not only eventually.
* `CtxAt` : one context whose records show a fixed finite pattern (`S` pending, `T` terminal positions) with fixed radii. Then core, box,
  active set, near set and exterior sites are images of fixed sets of positions, and `CtxAt.eC` is a chart of the box.
* `tctx_of` : the hypotheses `TCtx` of the heat box from the convergence of the records.
-/

namespace Anderson3D.PrefixClear

open Filter Topology Set Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.ResetGeom Anderson3D.GapBIn
open Anderson3D.AdaptiveHeat Anderson3D.HeatExec Anderson3D.HeatDynamics Anderson3D.Multiscale Anderson3D.GapB
open Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixCommit
open AndersonTools AndersonTools.Freedman

noncomputable section

/-! ## 1. Restriction to good points -/

section Restrict

variable {X S : Type*} {l : ℝ → Filter X} {C : Set ℝ} {G : ℝ → X → Prop}

/-- Pairs of a factor and a member with the property `G`. -/
abbrev Good (G : ℝ → X → Prop) : Type _ := {p : ℝ × X // G p.1 p.2}

open Classical in
/-- The filters on the good points. -/
def resF (l : ℝ → Filter X) (C : Set ℝ) (G : ℝ → X → Prop) (κ : ℝ) : Filter (Good G) :=
  if κ ∈ C then comap Subtype.val (map (Prod.mk κ) (l κ)) else ⊤

lemma ev_res {κ : ℝ} (hκ : κ ∈ C) {Q : Good G → Prop} : (∀ᶠ p in resF l C G κ, Q p) ↔ ∀ᶠ x in l κ, ∀ h : G κ x, Q ⟨(κ, x), h⟩ := by
  unfold resF
  rw [ite_eq_left hκ, eventually_comap, eventually_map]
  refine eventually_congr (.of_forall fun x => ⟨fun h hg => h ⟨(κ, x), hg⟩ rfl, fun h p hp => ?_⟩)
  obtain ⟨p, hp'⟩ := p
  obtain rfl : p = (κ, x) := hp
  exact h hp'

lemma neBot_res [∀ κ, NeBot (l κ)] (hG : ∀ κ ∈ C, ∀ᶠ x in l κ, G κ x) (hne : Nonempty (Good G)) (κ : ℝ) : NeBot (resF l C G κ) := by
  by_cases hκ : κ ∈ C
  · refine ⟨fun h => ?_⟩
    have h1 : ∀ᶠ p in resF l C G κ, (fun _ => False) p := by rw [h]; exact eventually_bot
    obtain ⟨x, h2, h3⟩ := (((ev_res hκ).1 h1).and (hG κ hκ)).exists
    exact h2 h3
  · unfold resF; rw [ite_eq_right hκ]; infer_instance

lemma good_nonempty [∀ κ, NeBot (l κ)] (hG : ∀ κ ∈ C, ∀ᶠ x in l κ, G κ x) (hC : C.Nonempty) : Nonempty (Good G) :=
  let ⟨κ, hκ⟩ := hC; let ⟨x, hx⟩ := (hG κ hκ).exists; ⟨⟨(κ, x), hx⟩⟩

lemma stable_res {F : ℝ → X → S} (h : StableOn l C F) : StableOn (resF l C G) C fun _ p => F p.1.1 p.1.2 :=
  let ⟨B, hB, h⟩ := h
  ⟨B, hB, fun κ hκ hn => let ⟨s, hs⟩ := h κ hκ hn; ⟨s, (ev_res hκ).2 (hs.mono fun _ hx _ => hx)⟩⟩

lemma stable_of_res (hG : ∀ κ ∈ C, ∀ᶠ x in l κ, G κ x) {F : ℝ → X → S} {F' : ℝ → Good G → S} (h : StableOn (resF l C G) C F')
    (he : ∀ κ x (h : G κ x), F' κ ⟨(κ, x), h⟩ = F κ x) : StableOn l C F :=
  let ⟨B, hB, h⟩ := h
  ⟨B, hB, fun κ hκ hn => let ⟨s, hs⟩ := h κ hκ hn
    ⟨s, by filter_upwards [(ev_res hκ).1 hs, hG κ hκ] with x h1 h2; rw [← he κ x h2]; exact h1 h2⟩⟩

lemma fix_of_res (hG : ∀ κ ∈ C, ∀ᶠ x in l κ, G κ x) {F : ℝ → X → S} {F' : ℝ → Good G → S} (h : Fix (resF l C G) C F')
    (he : ∀ κ x (h : G κ x), F' κ ⟨(κ, x), h⟩ = F κ x) : Fix l C F :=
  let ⟨B, D, hB, hD, h⟩ := h
  ⟨B, D, hB, hD, fun κ hκ hn => let ⟨s, h0, hs⟩ := h κ hκ hn
    ⟨s, h0, by filter_upwards [(ev_res hκ).1 hs, hG κ hκ] with x h1 h2; rw [← he κ x h2]; exact h1 h2⟩⟩

lemma ev_to_res {κ : ℝ} (hκ : κ ∈ C) {Q : ℝ → X → Prop} (h : ∀ᶠ x in l κ, Q κ x) : ∀ᶠ p in resF l C G κ, Q p.1.1 p.1.2 :=
  (ev_res (Q := fun p => Q p.1.1 p.1.2) hκ).2 (h.mono fun _ hx _ => hx)

lemma tame_res [TopologicalSpace S] {F : ℝ → X → S} (h : TameOn l C F) : TameOn (resF l C G) C fun _ p => F p.1.1 p.1.2 :=
  let ⟨B, D, hB, hD, h⟩ := h
  ⟨B, D, hB, hD, fun κ hκ hn => let ⟨y, hy, ht⟩ := h κ hκ hn
    ⟨y, hy, fun U hU => mem_map.2 (ev_to_res hκ (Q := fun κ x => F κ x ∈ U) (ht hU))⟩⟩

/-- A discrete quantity is stable if its image under an injective map is. -/
lemma stable_of_inj {S' : Type*} [∀ κ, NeBot (l κ)] {F : ℝ → X → S} {g : S → S'} (hg : Function.Injective g)
    (h : StableOn l C fun κ x => g (F κ x)) : StableOn l C F :=
  let ⟨B, hB, h⟩ := h
  ⟨B, hB, fun κ hκ hn => by
    obtain ⟨s, hs⟩ := h κ hκ hn
    obtain ⟨x₀, h0⟩ := hs.exists
    exact ⟨F κ x₀, hs.mono fun x hx => hg (hx.trans h0.symm)⟩⟩

lemma stable_of_all {F : ℝ → X → S} (s : S) (h : ∀ κ x, F κ x = s) : StableOn l C F :=
  ⟨∅, countable_empty, fun κ _ _ => ⟨s, .of_forall fun x => h κ x⟩⟩

end Restrict

/-! ## 2. One context -/

section One

variable {P : ScaleParams} {H : HorizonConfig P}

/-- The chart with root `0`. -/
abbrev ph (L : ℕ) : P3 → Torus3D L := coordChart 0 0

/-- **The context of the anchor at `c`**, with a fixed pattern: `S` are the pending positions and `T` the terminal ones among the sites read;
`ρ` is the radius of the sites read, `rc`, `ri`, `rn` the radii of connection, of the box and of the near set. -/
structure CtxAt (s B0 : ℕ) (c : P3) (S T : Finset P3) (ρ rc ri rn : ℕ) (R : Torus3D H.L → SiteRec) (cv : Torus3D H.L → ℝ) (lo hi : ℝ)
    (ctx : HeatExecCtx H.L) : Prop where
  loc : IsLocalCtx P H s B0 (ph H.L c) R cv lo hi ctx
  big : 18 * (ρ + ri + 1) < H.L
  pend : recPend R = S.image (ph H.L)
  term : recTerm R = T.image (ph H.L)
  hS : S ⊆ cube c ρ
  hT : T ⊆ cube c ρ
  hrc : clearingRConn (H.clock (s + 1)) = rc
  hri : clearingRInner (H.clock (s + 1)) = ri
  hrn : ⌊2 * H.clock (s + 1) ^ (-4 : ℝ)⌋₊ = rn

/-- Positions of the core. -/
abbrev coreP (S : Finset P3) (rc : ℕ) (c : P3) : Finset P3 := coreZ S rc c

/-- Positions of the box. -/
def boxP (S T : Finset P3) (ρ rc ri : ℕ) (c : P3) : Finset P3 := boxZ T (coreP S rc c) ri (cube c (ρ + ri + 1))

/-- A position of the near set. -/
def IsNear (S T : Finset P3) (rc rn : ℕ) (c z : P3) : Prop := z ∉ T ∧ ∃ b ∈ coreP S rc c, d1 z b ≤ rn

open Classical in
/-- Positions of the exterior sites. -/
def extP (S T : Finset P3) (ρ rc ri rn : ℕ) (c : P3) : Finset P3 :=
  (boxP S T ρ rc ri c).filter fun z => IsNear S T rc rn c z ∧ z ∉ coreP S rc c

lemma recDiag_eq (r : SiteRec) (t : ℝ) : recDiag r t = if r.kind = .terminal then (r.a : ℂ) else (r.a : ℂ) - (t : ℂ) * r.r := by
  unfold recDiag; cases r.kind <;> simp

lemma boxP_sub {c : P3} {S T : Finset P3} {ρ rc ri : ℕ} : boxP S T ρ rc ri c ⊆ cube c (ρ + ri + 1) := by
  classical
  intro z hz
  unfold boxP boxZ at hz; exact (Finset.mem_filter.1 hz).1

namespace CtxAt

variable {s B0 : ℕ} {c : P3} {S T : Finset P3} {ρ rc ri rn : ℕ} {R : Torus3D H.L → SiteRec} {cv : Torus3D H.L → ℝ} {lo hi : ℝ}
  {ctx : HeatExecCtx H.L} (h : CtxAt s B0 c S T ρ rc ri rn R cv lo hi ctx)
include h

lemma t_eq : ctx.D.inp.t = H.clock (s + 1) := h.loc.inp.t_eq

lemma S_sub : S ⊆ cube c (ρ + ri + 1) := h.hS.trans (cube_mono (by omega))

lemma T_sub : T ⊆ cube c (ρ + ri + 1) := h.hT.trans (cube_mono (by omega))

lemma core_sub : coreP S rc c ⊆ cube c (ρ + ri + 1) := (coreZ_sub _ _ _).trans h.S_sub

lemma c_mem : c ∈ S := by
  have h1 := h.loc.pend
  rw [h.pend] at h1
  exact (mem_image_chart 0 h.big h.S_sub (self_mem_cube c _)).1 h1

lemma c_core : c ∈ coreP S rc c := by
  classical
  unfold coreP coreZ; exact Finset.mem_filter.2 ⟨h.c_mem, .refl⟩

lemma rec_core : recCore R (H.clock (s + 1)) (ph H.L c) = (coreP S rc c).image (ph H.L) := by
  unfold recCore
  rw [h.pend, h.hrc]
  exact pendComp_chart 0 h.big h.S_sub rc (self_mem_cube c _)

lemma B_eq : ctx.D.inp.B = (coreP S rc c).image (ph H.L) := by rw [h.loc.inp.B_eq, h.rec_core]

lemma Q_eq : ctx.D.inp.Q = (boxP S T ρ rc ri c).image (ph H.L) := by
  rw [h.loc.inp.Q_eq]
  unfold recBox
  rw [h.rec_core, h.term, h.hri]
  exact cutBox_chart 0 ctx.D.hL3 h.big h.hT ((coreZ_sub _ _ _).trans h.hS)

lemma mem_Q {z : P3} (hz : z ∈ boxP S T ρ rc ri c) : ph H.L z ∈ ctx.D.inp.Q := by rw [h.Q_eq]; exact Finset.mem_image_of_mem _ hz

lemma mem_B {z : P3} (hz : z ∈ boxP S T ρ rc ri c) : ph H.L z ∈ ctx.D.inp.B ↔ z ∈ coreP S rc c := by
  rw [h.B_eq]; exact mem_image_chart 0 h.big h.core_sub (boxP_sub hz)

lemma kind_iff {z : P3} (hz : z ∈ cube c (ρ + ri + 1)) : (R (ph H.L z)).kind = .terminal ↔ z ∈ T := by
  rw [← mem_image_chart 0 h.big h.T_sub hz, ← h.term]
  unfold recTerm
  rw [Finset.mem_filter]; exact (and_iff_right (Finset.mem_univ _)).symm

lemma mem_A {z : P3} (hz : z ∈ boxP S T ρ rc ri c) : ph H.L z ∈ ctx.D.inp.A0 ↔ z ∉ T := by
  rw [h.loc.inp.A0_eq, Finset.mem_filter, and_iff_right (h.mem_Q hz), Ne, h.kind_iff (boxP_sub hz)]

lemma mem_K {z : P3} (hz : z ∈ boxP S T ρ rc ri c) : ph H.L z ∈ heatNearSet ctx.D.inp ↔ IsNear S T rc rn c z := by
  have h0 : 0 ≤ 2 * H.clock (s + 1) ^ (-4 : ℝ) := mul_nonneg two_pos.le (Real.rpow_nonneg (H.clock_pos _).le _)
  unfold heatNearSet IsNear
  rw [Finset.mem_filter, h.mem_A hz, h.B_eq, h.t_eq]
  refine and_congr_right fun _ => ?_
  simp only [Finset.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun b => and_congr_right fun hb => ?_
  rw [chart_d1 0 h.big (boxP_sub hz) (h.core_sub hb), ← h.hrn, Nat.le_floor_iff h0]

lemma mem_ext {z : P3} (hz : z ∈ boxP S T ρ rc ri c) : ph H.L z ∈ ctx.D.extCoords ↔ z ∈ extP S T ρ rc ri rn c := by
  classical
  unfold HeatEntryData.extCoords extP
  rw [Finset.mem_sdiff, h.mem_K hz, h.mem_B hz, Finset.mem_filter, and_iff_right hz]

/-- **The chart of the box.** -/
def eC : {z // z ∈ boxP S T ρ rc ri c} ≃ {x // x ∈ ctx.D.inp.Q} :=
  Equiv.ofBijective (fun z => ⟨ph H.L z.1, h.mem_Q z.2⟩) ⟨fun z z' hz =>
    Subtype.ext (chart_inj 0 h.big (boxP_sub z.2) (boxP_sub z'.2) (congrArg Subtype.val hz)), fun x => by
    obtain ⟨x, hx⟩ := x
    have h1 := hx
    rw [h.Q_eq] at h1
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h1
    exact ⟨⟨z, hz⟩, rfl⟩⟩

lemma eC_val (z : {z // z ∈ boxP S T ρ rc ri c}) : (h.eC z).1 = ph H.L z.1 := rfl

/-- **The order of the exterior sites** is the lexicographic order of the positions. -/
theorem ext_list : (ctx.extCoordList.map (pe h.eC)).map Subtype.val = slotsZ (extP S T ρ rc ri rn c) := by
  classical
  have hv : ∀ x : {x // x ∈ ctx.D.extCoords}, ph H.L (pe h.eC x).1 = x.1 := fun x => by rw [← h.eC_val]; exact e_pe_val h.eC x
  have hmem : ∀ x : {x // x ∈ ctx.D.extCoords}, (pe h.eC x).1 ∈ cube c (ρ + ri + 1) := fun x => boxP_sub (pe h.eC x).2
  unfold HeatExecCtx.extCoordList slotsZ
  rw [List.map_map, ← sortBy_mapOn (Subtype.val ∘ pe h.eC) (f' := keyZ) Finset.univ.toList fun x _ y _ => ?_]
  · refine SiteOrd.sortBy_congr keyZ_injective ((List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).2 fun z => ?_)
    · exact (List.nodup_map_iff (Subtype.val_injective.comp (pe h.eC).injective)).2 (Finset.nodup_toList _)
    · rw [Finset.mem_toList, List.mem_map]
      constructor
      · rintro ⟨x, -, rfl⟩
        refine (h.mem_ext (pe h.eC x).2).1 ?_
        rw [hv]; exact x.2
      · intro hz
        have hzQ : z ∈ boxP S T ρ rc ri c := by unfold extP at hz; exact (Finset.mem_filter.1 hz).1
        have hx := (h.mem_ext hzQ).2 hz
        exact ⟨⟨_, hx⟩, Finset.mem_toList.2 (Finset.mem_univ _), chart_inj 0 h.big (hmem _) (boxP_sub hzQ) (hv ⟨_, hx⟩)⟩
  · have h1 := key_chart 0 h.big h.core_sub ⟨c, h.c_core⟩ (hmem x) (hmem y)
    change keyZ (pe h.eC x).1 ≤ keyZ (pe h.eC y).1 ↔ _
    rw [h.B_eq, ← h1]
    exact Iff.of_eq (by rw [← hv x, ← hv y])

open Classical in
lemma y0_eq {z : P3} (hz : z ∈ boxP S T ρ rc ri c) : ctx.D.inp.y0 (ph H.L z) =
    if z ∈ T then ((R (ph H.L z)).a : ℂ) else ((R (ph H.L z)).a : ℂ) - (H.clock (s + 1) : ℂ) * (R (ph H.L z)).r := by
  rw [h.loc.inp.y0_eq]
  dsimp only
  rw [ite_eq_left (h.mem_Q hz), recDiag_eq]
  by_cases h1 : z ∈ T
  · rw [ite_eq_left h1, ite_eq_left ((h.kind_iff (boxP_sub hz)).2 h1)]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 ((h.kind_iff (boxP_sub hz)).1 h2)]

lemma b_eq {z : P3} (hz : z ∈ boxP S T ρ rc ri c) : ctx.D.inp.b_ext (ph H.L z) = (R (ph H.L z)).a := by
  rw [h.loc.inp.b_eq]; exact ite_eq_left (h.mem_Q hz)

lemma r_eq {z : P3} (hz : z ∈ boxP S T ρ rc ri c) : ctx.D.inp.r_ext (ph H.L z) = (R (ph H.L z)).r := by
  rw [h.loc.inp.r_eq]; exact ite_eq_left (h.mem_Q hz)

end CtxAt

end One

/-! ## 3. The family -/

section Family

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {s B0 : ℝ → X → ℕ} {c : P3} {S T : Finset P3} {ρ rc ri rn : ℕ}
  {R : ∀ κ x, Torus3D (H κ x).L → SiteRec} {cv : ∀ κ x, Torus3D (H κ x).L → ℝ} {a₀ b₀ : ℝ} {ctx : ∀ κ x, HeatExecCtx (H κ x).L}

/-- **The heat context of an anchor satisfies `TCtx`** if the records at the positions of the box converge. -/
theorem tctx_of [∀ κ, NeBot (l κ)] (h : ∀ κ x, CtxAt (s κ x) (B0 κ x) c S T ρ rc ri rn (R κ x) (cv κ x) a₀ b₀ (ctx κ x)) (hC : C ⊆ Ioi 0)
    (hκ : ∀ κ ∈ C, ∀ᶠ x in l κ, (H κ x).κ.val = κ) (hB0 : StableOn l C B0)
    (hn : CtxNums l C (fun κ x => (H κ x).clock (s κ x + 1)) (fun κ x => (H κ x).lam) (fun κ x => (H κ x).clock (H κ x).m)
      (fun κ x => heatEntryABound (P κ x)) (fun κ x => heatEntryCD (P κ x)) fun κ x => heatEntryCin (P κ x))
    (ha : ∀ z ∈ boxP S T ρ rc ri c, TameOn l C fun κ x => (R κ x (ph _ z)).a)
    (hr : ∀ z ∈ boxP S T ρ rc ri c, TameOn l C fun κ x => (R κ x (ph _ z)).r)
    (hcv : ∀ z ∈ boxP S T ρ rc ri c, TameOn l C fun κ x => cv κ x (ph _ z)) :
    TCtx l C ctx (fun κ x => (h κ x).eC) a₀ b₀ := by
  classical
  have ht : (fun κ x => (H κ x).clock (s κ x + 1)) = fun κ x => (ctx κ x).D.inp.t := funext₂ fun κ x => (h κ x).t_eq.symm
  have hlam : (fun κ x => (H κ x).lam) = fun κ x => (ctx κ x).D.inp.lam := funext₂ fun κ x => (h κ x).loc.inp.lam_eq.symm
  have htf : (fun κ x => (H κ x).clock (H κ x).m) = fun κ x => (ctx κ x).D.inp.t_f := funext₂ fun κ x => (h κ x).loc.inp.tf_eq.symm
  have hAb : (fun κ x => heatEntryABound (P κ x)) = fun κ x => (ctx κ x).D.inp.A_bound := funext₂ fun κ x => (h κ x).loc.inp.A_eq.symm
  have hcD : (fun κ x => heatEntryCD (P κ x)) = fun κ x => (ctx κ x).D.c_D := funext₂ fun κ x => (h κ x).loc.consts.1.symm
  have hCi : (fun κ x => heatEntryCin (P κ x)) = fun κ x => (ctx κ x).D.C_in := funext₂ fun κ x => (h κ x).loc.consts.2.1.symm
  have hn' := hn
  rw [ht, hlam, htf, hAb, hcD, hCi] at hn
  have hbx : ∀ i : {z // z ∈ boxP S T ρ rc ri c}, TameOn l C fun κ x => (ctx κ x).D.inp.b_ext ((h κ x).eC i).1 := fun i =>
    (ha i.1 i.2).congr fun κ _ => .of_forall fun x => ((h κ x).b_eq i.2).symm
  have hext : ∀ i : {z // z ∈ boxP S T ρ rc ri c}, StableOn l C fun κ x => decide (((h κ x).eC i).1 ∈ (ctx κ x).D.extCoords) := fun i =>
    stable_of_all (decide (i.1 ∈ extP S T ρ rc ri rn c)) fun κ x => decide_eq_decide.2 ((h κ x).mem_ext i.2)
  exact
    { sub := hC
      fac := fun κ hκ' => (hκ κ hκ').mono fun x hx => by rw [(h κ x).loc.inp.κ_eq]; exact hx
      lo := fun κ _ => .of_forall fun x => (h κ x).loc.lo_eq
      hi := fun κ _ => .of_forall fun x => (h κ x).loc.hi_eq
      t := hn.t
      t0 := hn.t0
      cD := hn.cD
      lam := hn.lam
      tf := hn.tf
      Ab := hn.Ab
      y0 := fun i => by
        by_cases hi : i.1 ∈ T
        · refine ((ha i.1 i.2).map_continuous Complex.continuous_ofReal).congr fun κ _ => .of_forall fun x => ?_
          rw [(h κ x).eC_val, (h κ x).y0_eq i.2, ite_eq_left hi]
        · refine (((ha i.1 i.2).prodMk (hn'.t.prodMk (hr i.1 i.2))).map_continuous
            (g := fun p : ℝ × ℝ × ℂ => (p.1 : ℂ) - (p.2.1 : ℂ) * p.2.2) (by fun_prop)).congr fun κ _ => .of_forall fun x => ?_
          rw [(h κ x).eC_val, (h κ x).y0_eq i.2, ite_eq_right hi]
      bx := hbx
      rx := fun i => (hr i.1 i.2).congr fun κ _ => .of_forall fun x => ((h κ x).r_eq i.2).symm
      yc := fun i => (hcv i.1 i.2).congr fun κ _ => .of_forall fun x => by rw [(h κ x).loc.core]; rfl
      adj := stable_of_all (fun i j => decide (d1 i.1 j.1 = 1)) fun κ x => funext₂ fun i j => by
        refine decide_eq_decide.2 ?_
        unfold torusAdj
        rw [(h κ x).eC_val, (h κ x).eC_val, chart_d1 0 (h κ x).big (boxP_sub i.2) (boxP_sub j.2)]
      dist := fun i j => stable_of_all (d1 i.1 j.1) fun κ x => chart_d1 0 (h κ x).big (boxP_sub i.2) (boxP_sub j.2)
      A := stable_of_all (fun i => decide (i.1 ∉ T)) fun κ x => funext fun i => decide_eq_decide.2 ((h κ x).mem_A i.2)
      B := stable_of_all (fun i => decide (i.1 ∈ coreP S rc c)) fun κ x => funext fun i => decide_eq_decide.2 ((h κ x).mem_B i.2)
      K := stable_of_all (fun i => decide (IsNear S T rc rn c i.1)) fun κ x => funext fun i => decide_eq_decide.2 ((h κ x).mem_K i.2)
      ord := stable_of_inj (List.map_injective_iff.2 Subtype.val_injective) (stable_of_all _ fun κ x => (h κ x).ext_list)
      rev := fun i => PrefixRule.stableOn_and_nonneg (hext i) (hbx i) fun κ hκ' => by
        obtain ⟨g, hg, h1⟩ := hn.gap κ hκ'
        refine ⟨Real.sqrt g, Real.sqrt_pos.2 hg, h1.mono fun x hx hi => .inr ?_⟩
        have h2 := (ctx κ x).D.hb_ext _ hi
        exact Real.sqrt_le_iff.2 ⟨abs_nonneg _, by rw [sq_abs]; linarith⟩
      late := hn.late
      J := hn.J.map (· + 4)
      N := hn.N
      Mi := hn.Mi.map (· + 1)
      Mc := hn.Mc.map (· + 1)
      hop := hn.hop
      B0 := hB0.congr fun κ _ => .of_forall fun x => (h κ x).loc.inp.B0_eq.symm
      s4 := hn.s4
      s5 := hn.s5
      s9 := hn.s9
      sr := hn.sr
      sT := hn.sT }

end Family

end

end Anderson3D.PrefixClear
