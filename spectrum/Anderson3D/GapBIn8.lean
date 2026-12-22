import Anderson3D.GapBIn7

/-!
# Part B inputs, section 8: the energy cuts of one heat context

`heatCuts ctx ω` is the set of energies of `(E_lo, E_hi)` at which the followed branch address is not
locally constant.  It is finite, since such an energy is an end point of an initial cell or of a child
interval of some branch.

* `heatFinal_const` : the followed address and its final state are constant on the cells of `heatCuts`.
* `heatCuts_congr` : if the replies agree on the sites read by the branch followed at an energy `e` off
  the cuts, then the cell of `e` is the same for both replies.
* `card_heatCuts_le` : the number of cuts is at most `2 M_init + 2 M_child · #addresses`.
-/

namespace Anderson3D.GapBIn

open Set Filter Topology
open Anderson3D
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores
open Anderson3D.HeatExec
open AndersonTools

noncomputable section

/-! ## Tables of intervals -/

/-- End points of the intervals of a table. -/
def ends {M : ℕ} (e : Fin M → Option (ℝ × ℝ)) : Finset ℝ :=
  Finset.univ.biUnion fun i => match e i with
    | none => ∅
    | some p => {p.1, p.2}

lemma card_ends_le {M : ℕ} (e : Fin M → Option (ℝ × ℝ)) : (ends e).card ≤ M * 2 := by
  have h := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin M))
    (fun i => match e i with
      | none => (∅ : Finset ℝ)
      | some p => {p.1, p.2}) 2 fun i _ => by
        cases e i with
        | none => simp
        | some p => exact Finset.card_le_two
  simpa [ends] using h

lemma mem_Icc_eventually {a b c : ℝ} (ha : c ≠ a) (hb : c ≠ b) :
    ∀ᶠ E in 𝓝 c, (E ∈ Icc a b ↔ c ∈ Icc a b) := by
  have h1 : ∀ᶠ E in 𝓝 c, (a ≤ E ↔ a ≤ c) := by
    rcases lt_or_gt_of_ne ha with h | h
    · filter_upwards [Iio_mem_nhds h] with E hE
      exact ⟨fun h' => absurd hE (not_lt.mpr h'), fun h' => absurd h (not_lt.mpr h')⟩
    · filter_upwards [Ioi_mem_nhds h] with E hE
      exact ⟨fun _ => h.le, fun _ => (mem_Ioi.mp hE).le⟩
  have h2 : ∀ᶠ E in 𝓝 c, (E ≤ b ↔ c ≤ b) := by
    rcases lt_or_gt_of_ne hb with h | h
    · filter_upwards [Iio_mem_nhds h] with E hE
      exact ⟨fun _ => h.le, fun _ => (mem_Iio.mp hE).le⟩
    · filter_upwards [Ioi_mem_nhds h] with E hE
      exact ⟨fun h' => absurd hE (not_lt.mpr h'), fun h' => absurd h (not_lt.mpr h')⟩
  filter_upwards [h1, h2] with E g1 g2
  exact and_congr g1 g2

/-- Off the end points the least slot containing `E` is locally constant. -/
lemma pick_eventually {M : ℕ} (e : Fin M → Option (ℝ × ℝ)) {c : ℝ} (hc : c ∉ ends e) :
    ∀ᶠ E in 𝓝 c, pick e E = pick e c := by
  classical
  have h : ∀ i, ∀ᶠ E in 𝓝 c, ((∃ p, e i = some p ∧ E ∈ Icc p.1 p.2) ↔
      ∃ p, e i = some p ∧ c ∈ Icc p.1 p.2) := fun i => by
    cases hi : e i with
    | none => simp
    | some p =>
      have hp : ∀ x ∈ ({p.1, p.2} : Finset ℝ), c ≠ x := fun x hx hcx => hc (by
        unfold ends
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
        rw [hi]; exact hcx ▸ hx)
      filter_upwards [mem_Icc_eventually (hp p.1 (by simp)) (hp p.2 (by simp))] with E hE
      simp only [Option.some.injEq, exists_eq_left', hE]
  filter_upwards [eventually_all.mpr h] with E hE
  have hs : hitSet e E = hitSet e c := by
    unfold hitSet; exact Finset.filter_congr fun i _ => hE i
  unfold pick; simp only [hs]

/-! ## Cuts of a context -/

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

/-- Child table of a final state (empty if there is none). -/
def exitTable (r : RichHeatState ctx) : Fin ctx.M_child → Option (ℝ × ℝ) :=
  r.exitExcl.getD fun _ => none

/-- End points of the initial cells and of the child intervals of all branches. -/
def candCuts (ω : Replies ctx) : Finset ℝ :=
  ends (initIvl ctx) ∪
    (Finset.univ : Finset (Addr ctx)).biUnion fun a => ends (exitTable ctx (richRun ctx a ctx.N ω))

/-- The followed address is constant near `c`. -/
def LocConst (ω : Replies ctx) (c : ℝ) : Prop := ∀ᶠ E in 𝓝 c, heatAddr ctx ω E = heatAddr ctx ω c

open Classical in
/-- **Energy cuts of the heat context.** -/
def heatCuts (ω : Replies ctx) : Finset ℝ :=
  (candCuts ctx ω).filter fun c => c ∈ Ioo ctx.D.E_lo ctx.D.E_hi ∧ ¬ LocConst ctx ω c

variable {ctx}

lemma childSlot_eventually (r : RichHeatState ctx) {c : ℝ} (hc : c ∉ ends (exitTable ctx r)) :
    ∀ᶠ E in 𝓝 c, childSlot ctx r E = childSlot ctx r c := by
  unfold childSlot
  split_ifs
  · cases he : r.exitExcl with
    | none => simp
    | some e =>
      unfold exitTable at hc; rw [he] at hc
      filter_upwards [pick_eventually e hc] with E hE
      simp only [Option.bind_some, hE]
  · simp

lemma locConst_of_not_cand {ω : Replies ctx} {c : ℝ} (hc : c ∉ candCuts ctx ω) : LocConst ctx ω c := by
  classical
  unfold candCuts at hc
  rw [Finset.notMem_union] at hc
  have h1 : ∀ᶠ E in 𝓝 c, startAddr ctx E = startAddr ctx c := by
    filter_upwards [pick_eventually _ hc.1] with E hE
    unfold startAddr; rw [hE]
  have h2 : ∀ᶠ E in 𝓝 c, ∀ a : Addr ctx, nextAddr ctx ω E a = nextAddr ctx ω c a := by
    refine eventually_all.mpr fun a => ?_
    filter_upwards [childSlot_eventually (richRun ctx a ctx.N ω) fun h =>
      hc.2 (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, h⟩)] with E hE
    unfold nextAddr; rw [hE]
  unfold LocConst
  filter_upwards [h1, h2] with E g1 g2
  unfold heatAddr
  rw [g1, funext g2]

lemma mem_heatCuts {ω : Replies ctx} {c : ℝ} :
    c ∈ heatCuts ctx ω ↔ c ∈ Ioo ctx.D.E_lo ctx.D.E_hi ∧ ¬ LocConst ctx ω c := by
  classical
  unfold heatCuts
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨by_contra fun hn => h.2 (locConst_of_not_cand hn), h⟩⟩

/-- The followed address is constant on an interval without cuts. -/
lemma heatAddr_const_Icc {ω : Replies ctx} {a b : ℝ} (ha : a ∈ Ioo ctx.D.E_lo ctx.D.E_hi)
    (hb : b ∈ Ioo ctx.D.E_lo ctx.D.E_hi) (h : ∀ c ∈ Icc a b, c ∉ heatCuts ctx ω) (hab : a ≤ b) :
    heatAddr ctx ω a = heatAddr ctx ω b := by
  refine isPreconnected_Icc.constant (f := heatAddr ctx ω) (fun c hc => ?_) (left_mem_Icc.mpr hab)
    (right_mem_Icc.mpr hab)
  have hc' : LocConst ctx ω c := by_contra fun hn =>
    h c hc (mem_heatCuts.mpr ⟨⟨ha.1.trans_le hc.1, hc.2.trans_lt hb.2⟩, hn⟩)
  have hcont : ContinuousAt (heatAddr ctx ω) c :=
    tendsto_const_nhds.congr' (hc'.mono fun E hE => hE.symm)
  exact hcont.continuousWithinAt

/-- **The followed address and its final state are constant on the cells of `heatCuts`.** -/
theorem heatFinal_const {ω : Replies ctx} {e E : ℝ} (he : e ∈ Ioo ctx.D.E_lo ctx.D.E_hi)
    (hE : E ∈ Ioo ctx.D.E_lo ctx.D.E_hi) (he' : e ∉ heatCuts ctx ω) (hE' : E ∉ heatCuts ctx ω)
    (hs : Replay.sameCell (heatCuts ctx ω) e E) :
    heatAddr ctx ω e = heatAddr ctx ω E ∧ heatFinal ctx ω e = heatFinal ctx ω E := by
  have h : heatAddr ctx ω e = heatAddr ctx ω E := by
    have hkey : ∀ {a b : ℝ}, b ∉ heatCuts ctx ω → a ∉ heatCuts ctx ω →
        Replay.sameCell (heatCuts ctx ω) a b → ∀ c ∈ Icc a b, c ∉ heatCuts ctx ω :=
      fun {a b} hb ha hab c hc hm => by
        rcases hc.2.eq_or_lt with h1 | h1
        · exact hb (h1 ▸ hm)
        · have h2 := (hab c hm).mpr h1
          exact absurd hc.1 (not_le.mpr h2)
    rcases le_total e E with h1 | h1
    · exact heatAddr_const_Icc he hE (hkey hE' he' hs) h1
    · exact (heatAddr_const_Icc hE he (hkey he' hE' fun c hc => (hs c hc).symm) h1).symm
  exact ⟨h, by unfold heatFinal; rw [h]⟩

lemma heatCuts_side {ω ω' : Replies ctx} {e : ℝ} (he : e ∈ Ioo ctx.D.E_lo ctx.D.E_hi)
    (hagr : ∀ x ∈ (heatFinal ctx ω e).readSet, ω x = ω' x) {c : ℝ}
    (hc : c ∈ heatCuts ctx ω')
    (hno : ∀ k ∈ heatCuts ctx ω, k ∉ uIcc c e) : False := by
  obtain ⟨hcI, hcn⟩ := mem_heatCuts.mp hc
  have hsub : uIcc c e ⊆ Ioo ctx.D.E_lo ctx.D.E_hi := (ordConnected_Ioo).uIcc_subset hcI he
  -- `heatAddr ω` is constant near every point of the segment, with the value at `e`
  have hval : ∀ E ∈ uIcc c e, heatAddr ctx ω E = heatAddr ctx ω e := fun E hE => by
    have h1 : ∀ k ∈ uIcc E e, k ∉ heatCuts ctx ω := fun k hk hm =>
      hno k hm (uIcc_subset_uIcc hE right_mem_uIcc hk)
    rcases le_total E e with h | h
    · rw [uIcc_of_le h] at h1; exact heatAddr_const_Icc (hsub hE) he h1 h
    · rw [uIcc_of_ge h] at h1; exact (heatAddr_const_Icc he (hsub hE) h1 h).symm
  have hloc : LocConst ctx ω c := by_contra fun hn =>
    hno c (mem_heatCuts.mpr ⟨hcI, hn⟩) left_mem_uIcc
  apply hcn
  unfold LocConst at hloc ⊢
  have htr : ∀ E ∈ Ioo ctx.D.E_lo ctx.D.E_hi, heatAddr ctx ω E = heatAddr ctx ω e →
      heatAddr ctx ω' E = heatAddr ctx ω e := fun E hE h => by
    rw [← h]
    refine (heatAddr_congr hE fun x hx => hagr x ?_).1
    unfold heatFinal at hx ⊢; rwa [h] at hx
  have hce' := hval c left_mem_uIcc
  filter_upwards [hloc, Ioo_mem_nhds hcI.1 hcI.2] with E h1 h2
  rw [htr E h2 (h1.trans hce'), htr c hcI hce']

/-- **Unread replies do not move the cell.** If the replies agree on the sites read by the branch
followed at an energy `e` off the cuts, then `e` has the same cell for both, and is off both cut sets. -/
theorem heatCuts_congr {ω ω' : Replies ctx} {e : ℝ} (he : e ∈ Ioo ctx.D.E_lo ctx.D.E_hi)
    (he' : e ∉ heatCuts ctx ω) (hagr : ∀ x ∈ (heatFinal ctx ω e).readSet, ω x = ω' x) :
    e ∉ heatCuts ctx ω' ∧
      ∀ E, Replay.sameCell (heatCuts ctx ω) e E ↔ Replay.sameCell (heatCuts ctx ω') e E := by
  have hfin := (heatAddr_congr he hagr).2
  have hagr' : ∀ x ∈ (heatFinal ctx ω' e).readSet, ω' x = ω x := fun x hx =>
    (hagr x (hfin ▸ hx)).symm
  have hoff : e ∉ heatCuts ctx ω' := fun hm => by
    have hloc : LocConst ctx ω e := by_contra fun hn => he' (mem_heatCuts.mpr ⟨he, hn⟩)
    apply (mem_heatCuts.mp hm).2
    unfold LocConst at hloc ⊢
    filter_upwards [hloc, Ioo_mem_nhds he.1 he.2] with E h1 h2
    rw [(heatAddr_congr he hagr).1, ← h1]
    refine (heatAddr_congr h2 fun x hx => hagr x ?_).1
    unfold heatFinal at hx ⊢; rwa [h1] at hx
  -- a cut of one set strictly between `e` and `E` forces a cut of the other set there
  have key : ∀ {ω₁ ω₂ : Replies ctx}, e ∉ heatCuts ctx ω₁ → e ∉ heatCuts ctx ω₂ →
      (∀ x ∈ (heatFinal ctx ω₁ e).readSet, ω₁ x = ω₂ x) → ∀ E,
      Replay.sameCell (heatCuts ctx ω₁) e E → Replay.sameCell (heatCuts ctx ω₂) e E := by
    intro ω₁ ω₂ h0 h2 h3 E h1 c hc
    constructor
    · intro hlt
      by_contra hn
      refine heatCuts_side he h3 hc fun k hk hku => ?_
      rw [uIcc_of_le hlt.le] at hku
      have hke : k < e := lt_of_le_of_ne hku.2 fun h => h0 (h ▸ hk)
      exact hn (lt_of_le_of_lt hku.1 ((h1 k hk).mp hke))
    · intro hlt
      by_contra hn
      have hec : e ≤ c := not_lt.mp hn
      refine heatCuts_side he h3 hc fun k hk hku => ?_
      rw [uIcc_of_ge hec] at hku
      exact absurd ((h1 k hk).mpr (hku.2.trans_lt hlt)) (not_lt.mpr hku.1)
  exact ⟨hoff, fun E => ⟨key he' hoff hagr E, key hoff he' hagr' E⟩⟩

/-- Count of the cuts. -/
theorem card_heatCuts_le (ω : Replies ctx) :
    (heatCuts ctx ω).card ≤ ctx.M_init * 2 + Fintype.card (Addr ctx) * (ctx.M_child * 2) := by
  classical
  refine (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add (card_ends_le _)
    (Finset.card_biUnion_le_card_mul _ _ _ fun a _ => card_ends_le _)

end

end Anderson3D.GapBIn
