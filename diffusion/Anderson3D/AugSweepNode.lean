import Anderson3D.AugSweepRows

/-!
# The augmented sweep, part 21: the concrete stacking matrix, the start and the end of the sweep

* `Ust sh`: the rows are the sites twice (bits and reserves) and the measurement rows `e_i + c e_{i+u}`, kept also when an
  end is not active. `ust_stack`, `ust_rows`, `ust_cols`: its bounds. If the two ends of a measurement row coincide, its
  coefficient is `1 + c ≠ 0`.
* `CutRec M r`: the record `r` has the active set and the Green matrix of the mixed-mass state `M`.
* **`node_start`**: at mass one the node of `M` is `stackM` of the blocks of `r`.
* **`node_out`**: at any mass the entries of the node at the output indices are those of `obsK`.
* `cutRec_start`, `cutRec_end`: the states before and after a sweep.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapALegal
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

set_option linter.unusedSectionVars false

variable {L : ℕ} [NeZero L] {k : ℕ}

/-- The output index below a stacked index. -/
def under : Stk (Torus3D L) (Mix L k) → Torus3D L ⊕ Mix L k
  | Sum.inl x => Sum.inl x
  | Sum.inr i => i

/-- The coefficients of an output index. -/
def Uo (sh : Fin k → Diffu.Shape) (i : Torus3D L ⊕ Mix L k) (z : Torus3D L) : ℂ := ap sh (fun x => if x = z then 1 else 0) i

/-- **The stacking matrix.** -/
def Ust (sh : Fin k → Diffu.Shape) : Matrix (Stk (Torus3D L) (Mix L k)) (Torus3D L) ℂ := fun l => Uo sh (under l)

variable (sh : Fin k → Diffu.Shape)

lemma ap_eq_sum (v : Torus3D L → ℂ) (i : Torus3D L ⊕ Mix L k) : ap sh v i = ∑ z, Uo sh i z * v z := by
  unfold Uo
  rcases i with x | m
  · simp [ap]
  · simp only [ap, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    simp

lemma ust_mul (M : Matrix (Torus3D L) (Torus3D L) ℂ) (l l' : Stk (Torus3D L) (Mix L k)) :
    (Ust (L := L) sh * M * (Ust (L := L) sh)ᵀ) l l' = hh sh M (under l) (under l') := by
  unfold hh
  rw [ap_eq_sum]
  simp only [ap_eq_sum sh (M _), Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by unfold Ust; ring

lemma ust_bit (x z : Torus3D L) : Ust sh (bit x) z = if z = x then 1 else 0 := by
  change (if x = z then (1 : ℂ) else 0) = _
  exact if_congr eq_comm rfl rfl

lemma ust_res (x : Torus3D L) : Ust sh (res x) x ≠ 0 := by
  change (if x = x then (1 : ℂ) else 0) ≠ 0
  simp

lemma one_add_coef (c : Bool) : (1 : ℂ) + Diffu.coef c ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  cases c <;> simp [Diffu.coef] at h1

lemma uo_ne (m : Mix L k) (z : Torus3D L) : Uo sh (Sum.inr m) z ≠ 0 ↔ z = m.1 ∨ z = m.1 + projTorus L (sh m.2).1 := by
  have hc : Diffu.coef (sh m.2).2 ≠ 0 := fun h => by have := shape_norm (sh m.2).2; rw [h, norm_zero] at this; norm_num at this
  have h1c := one_add_coef (sh m.2).2
  change (if m.1 = z then (1 : ℂ) else 0) + Diffu.coef (sh m.2).2 * (if m.1 + projTorus L (sh m.2).1 = z then 1 else 0) ≠ 0 ↔ _
  by_cases h1 : m.1 = z <;> by_cases h2 : m.1 + projTorus L (sh m.2).1 = z
  · rw [ite_eq_left h1, ite_eq_left h2, mul_one]
    exact ⟨fun _ => Or.inl h1.symm, fun _ => h1c⟩
  · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, add_zero]
    exact ⟨fun _ => Or.inl h1.symm, fun _ => one_ne_zero⟩
  · rw [ite_eq_right h1, ite_eq_left h2, mul_one, zero_add]
    exact ⟨fun _ => Or.inr h2.symm, fun _ => hc⟩
  · rw [ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero]
    refine ⟨fun h => absurd rfl h, fun h => ?_⟩
    rcases h with h | h
    · exact absurd h.symm h1
    · exact absurd h.symm h2

lemma uo_norm_le (m : Mix L k) (z : Torus3D L) : ‖Uo sh (Sum.inr m) z‖ ≤
    (if m.1 = z then 1 else 0) + if m.1 + projTorus L (sh m.2).1 = z then 1 else 0 := by
  have h : ∀ p : Prop, [Decidable p] → ‖(if p then (1 : ℂ) else 0)‖ = if p then 1 else 0 := fun p _ => by
    split_ifs <;> simp
  refine (norm_add_le _ _).trans (add_le_add (h _).le ?_)
  rw [norm_mul, shape_norm, one_mul]; exact (h _).le

/-- **Bounds of the stacking matrix.** -/
theorem ust_stack : Stack (Ust (L := L) sh) (2 * k + 2) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs : ∀ y : Torus3D L, ∑ z, ‖(if y = z then (1 : ℂ) else 0)‖ = 1 := fun y => by
    simp only [apply_ite norm, norm_one, norm_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hs' : ∀ z : Torus3D L, ∑ y, ‖(if y = z then (1 : ℂ) else 0)‖ = 1 := fun y => by
    simp only [apply_ite norm, norm_one, norm_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨by linarith, fun l => ?_, fun z => ?_⟩
  · have h1 : ∀ x : Torus3D L, ∑ z, ‖Uo sh (Sum.inl x) z‖ ≤ 2 * k + 2 := fun x => by
      refine (hs x).le.trans ?_; linarith
    rcases l with x | x | m
    · exact h1 x
    · exact h1 x
    · refine (Finset.sum_le_sum fun z _ => uo_norm_le sh m z).trans ?_
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      linarith
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h2 : ∑ m : Mix L k, ‖Uo sh (Sum.inr m) z‖ ≤ 2 * k := by
      refine (Finset.sum_le_sum fun m _ => uo_norm_le sh m z).trans ?_
      rw [Finset.sum_add_distrib, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      have h3 : ∀ u : Torus3D L, ∑ i : Torus3D L, (if i + u = z then (1 : ℝ) else 0) = 1 := fun u => by
        rw [Fintype.sum_equiv (Equiv.addRight u) (fun i => if i + u = z then (1 : ℝ) else 0)
          (fun y => if y = z then (1 : ℝ) else 0) fun _ => rfl]
        simp
      simp only [h3, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      linarith
    have e1 : ∑ x : Torus3D L, ‖Ust sh (Sum.inl x) z‖ = 1 := hs' z
    have e2 : ∑ x : Torus3D L, ‖Ust sh (Sum.inr (Sum.inl x)) z‖ = 1 := hs' z
    rw [e1, e2]
    change 1 + (1 + ∑ m : Mix L k, ‖Uo sh (Sum.inr m) z‖) ≤ _
    linarith

/-- A row has at most two entries. -/
lemma ust_rows (l : Stk (Torus3D L) (Mix L k)) : (Finset.univ.filter fun z => Ust sh l z ≠ 0).card ≤ 2 * k + 2 := by
  have h1 : ∀ x : Torus3D L, (Finset.univ.filter fun z => Uo sh (Sum.inl x) z ≠ 0).card ≤ 2 * k + 2 := fun x => by
    refine (Finset.card_le_card (t := {x}) fun z hz => ?_).trans (by simp)
    have := (Finset.mem_filter.1 hz).2
    simp only [Uo, ap] at this
    rw [Finset.mem_singleton]
    by_contra h
    exact this (ite_eq_right fun h' => h h'.symm)
  rcases l with x | x | m
  · exact h1 x
  · exact h1 x
  · refine (Finset.card_le_card (t := {m.1, m.1 + projTorus L (sh m.2).1}) fun z hz => ?_).trans
      (Finset.card_le_two.trans (by omega))
    have := (uo_ne sh m z).1 (Finset.mem_filter.1 hz).2
    simpa using this

/-- A site is touched by at most `2 k + 2` rows. -/
lemma ust_cols (z : Torus3D L) : (Finset.univ.filter fun l => Ust (k := k) sh l z ≠ 0).card ≤ 2 * k + 2 := by
  let f : Fin k → Bool → Torus3D L := fun o c => if c then z else z - projTorus L (sh o).1
  have : (Finset.univ.filter fun l => Ust (k := k) sh l z ≠ 0) ⊆
      ({bit z, res z} : Finset (Stk (Torus3D L) (Mix L k))) ∪
        (Finset.univ : Finset (Fin k × Bool)).image fun p => mea (f p.1 p.2, p.1) := fun l hl => by
    have hl := (Finset.mem_filter.1 hl).2
    have h1 : ∀ x : Torus3D L, Uo sh (Sum.inl x) z ≠ 0 → x = z := fun x hx => by
      by_contra h; exact hx (ite_eq_right h)
    rcases l with x | x | m
    · rw [h1 x hl]; simp
    · rw [h1 x hl]; simp
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ?_)
      rcases (uo_ne sh m z).1 hl with h | h
      · exact ⟨(m.2, true), Finset.mem_univ _, by simp [f, h]⟩
      · exact ⟨(m.2, false), Finset.mem_univ _, by simp [f, h]⟩
  refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
  have h2 := (Finset.card_le_two (a := (bit z : Stk (Torus3D L) (Mix L k))) (b := res z))
  have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin k × Bool)))
    (f := fun p => (mea (f p.1 p.2, p.1) : Stk (Torus3D L) (Mix L k)))
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h3
  omega

/-! ## The record of a mixed-mass state -/

/-- The record `r` has the active set and the Green matrix of `M`. -/
structure CutRec (M : MassState L) (r : Diffu.StageRec L) : Prop where
  D : r.D = M.act
  g : ∀ x y, r.g x y = if x ∈ M.act ∧ y ∈ M.act then M.res x y else 0

variable {κ : ℂ →+* ℂ} {M : MassState L} {r : Diffu.StageRec L}

lemma live_iff (h : CutRec M r) (i : Torus3D L ⊕ Mix L k) :
    (Sum.inr i : Stk (Torus3D L) (Mix L k)) ∈ liveS (Ust sh) bit M.act M.mass ↔ i ∈ liveO r sh := by
  rw [mem_liveS]
  have h1 : (∀ x, (Sum.inr i : Stk (Torus3D L) (Mix L k)) = bit x → M.mass x = 1) := fun x hx => by simp [bit] at hx
  rw [and_iff_left h1]
  rcases i with x | m
  · rw [mem_liveO_inl, h.D]
    constructor
    · exact fun h2 => h2 x (ust_res sh x)
    · intro h2 z hz
      have : x = z := by by_contra hc; exact hz (ite_eq_right hc)
      rw [← this]; exact h2
  · rw [mem_liveO_inr, h.D]
    constructor
    · exact fun h2 => ⟨h2 _ ((uo_ne sh m _).2 (Or.inl rfl)), h2 _ ((uo_ne sh m _).2 (Or.inr rfl))⟩
    · rintro ⟨h2, h3⟩ z hz
      rcases (uo_ne sh m z).1 hz with h4 | h4 <;> rw [h4] <;> assumption

lemma live_bit (x : Torus3D L) : (bit x : Stk (Torus3D L) (Mix L k)) ∈ liveS (Ust sh) bit M.act M.mass ↔
    x ∈ M.act ∧ M.mass x = 1 := by
  rw [mem_liveS]
  refine and_congr ⟨fun h2 => h2 x (by rw [ust_bit]; simp), fun h2 z hz => ?_⟩ ⟨fun h2 => h2 x rfl, fun h2 y hy => ?_⟩
  · have : z = x := by by_contra hc; exact hz (by rw [ust_bit]; exact ite_eq_right hc)
    rw [this]; exact h2
  · rw [← Sum.inl.inj hy]; exact h2

lemma stackKM_eq (h : CutRec M r) (iso : ∀ x : ℝ, κ (x : ℂ) = x) (ht : 0 ≤ M.t) (l l' : Stk (Torus3D L) (Mix L k)) :
    stackKM κ (Ust sh) M l l' = M.t * (hh sh r.g (under l) (under l') * κ (hh sh r.g (under l) (under l'))) := by
  have h1 : rawM M = (Real.sqrt M.t : ℂ) • r.g := by
    funext x y
    rw [Matrix.smul_apply, h.g]
    unfold rawM
    split_ifs <;> simp
  have h2 : ∀ i j, hh sh ((Real.sqrt M.t : ℂ) • r.g) i j = Real.sqrt M.t * hh sh r.g i j := fun i j => by
    unfold hh
    rcases i with x | m <;> rcases j with y | m' <;> simp only [ap, Matrix.smul_apply, smul_eq_mul] <;> ring
  unfold stackKM
  rw [ust_mul, h1, h2, map_mul, iso]
  have h3 : (Real.sqrt M.t : ℂ) * Real.sqrt M.t = M.t := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  rw [← h3]; ring

/-- **The entries of the node at the output indices.** -/
theorem node_out (h : CutRec M r) (hp : Padded r) (iso : ∀ x : ℝ, κ (x : ℂ) = x) (ht : 0 ≤ M.t)
    (i j : Torus3D L ⊕ Mix L k) : (nodeM κ (Ust sh) bit M).M (Sum.inr i) (Sum.inr j) = obsK κ r sh M.t i j := by
  change boxM _ _ _ _ = _
  unfold boxM
  rw [obsK_eq sh hp]
  refine if_congr (and_congr (live_iff sh h i) (live_iff sh h j)) ?_ rfl
  exact stackKM_eq sh h iso ht _ _

/-- **The node at mass one.** -/
theorem node_start (h : CutRec M r) (hp : Padded r) (iso : ∀ x : ℝ, κ (x : ℂ) = x) (ht : 0 ≤ M.t)
    (hm : ∀ x ∈ M.act, M.mass x = 1) :
    (nodeM κ (Ust sh) bit M).M = stackM (obsN κ r M.t) (obsB κ r sh M.t) (obsC κ r sh M.t) := by
  have hl : ∀ l : Stk (Torus3D L) (Mix L k), l ∈ liveS (Ust sh) bit M.act M.mass ↔ under l ∈ liveO r sh := fun l => by
    rcases l with x | i
    · change _ ↔ (Sum.inl x : Torus3D L ⊕ Mix L k) ∈ _
      rw [mem_liveO_inl, h.D]
      exact (live_bit sh x).trans ⟨fun h' => h'.1, fun h' => ⟨h', hm x h'⟩⟩
    · exact live_iff sh h i
  funext l l'
  have h1 : (nodeM κ (Ust sh) bit M).M l l' = obsK κ r sh M.t (under l) (under l') := by
    change boxM _ _ _ _ = _
    unfold boxM
    rw [obsK_eq sh hp]
    exact if_congr (and_congr (hl l) (hl l')) (stackKM_eq sh h iso ht _ _) rfl
  rw [h1]
  rcases l with x | x | m <;> rcases l' with y | y | m' <;> rfl

lemma padded_recOf (hL : 3 ≤ L) (st : GlobalStageState L) : Padded (recOf st) := by
  refine ⟨fun x hx => ite_eq_right hx, fun x y hxy => ite_eq_right fun h' => ?_, fun x y => ?_⟩
  · rcases hxy with h1 | h1
    · exact h1 h'.1
    · exact h1 h'.2
  · have h1 : st.fullRes x y = st.fullRes y x := by
      rw [← (MassState.matches_ofStage st).res_eq]; exact (MassState.ofStage st).res_symm hL x y
    change (if _ then _ else _) = if _ then _ else _
    rw [h1]
    exact if_congr and_comm rfl rfl

lemma cutRec_of_matches {st : GlobalStageState L} (h : MassState.Matches M st) : CutRec M (recOf st) :=
  ⟨h.act_eq.symm, fun x y => by
    change (if _ then _ else _) = _
    rw [h.act_eq, h.res_eq]⟩

section Sweep

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ} {Ω : Type} {sch : SweepSchedule P H Ω s} {ω : Ω}
  {d : ∀ k, TileDecision sch k} {st0 : GlobalStageState H.L}

lemma matches_start (h : st0.t = H.clock s) : MassState.Matches (accM sch (SweepAccM.init sch.nT st0)) st0 :=
  ⟨rfl, fun _ => MassState.CoreEq.refl _, fun i hi => by
    change (if i ∈ st0.activeSet then (1 : ℝ) else 0) * H.clock s = st0.t
    rw [ite_eq_left hi, one_mul, h]⟩

lemma matches_end (hq : ∀ i ∈ (sweepRunM sch ω d st0).st.activeSet, (sweepRunM sch ω d st0).mass i = P.q) :
    MassState.Matches (accM sch (prefixAccM sch ω d st0 sch.order.length)) (sweepEndM sch ω d st0) := by
  rw [prefixAccM_length]
  have hs : ∀ i, MassState.CoreEq ((sweepRunM sch ω d st0).st.site i) ((sweepEndM sch ω d st0).site i) := fun i => by
    unfold sweepEndM markPending
    dsimp only
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact MassState.CoreEq.refl _
  refine ⟨rfl, hs, fun i hi => ?_⟩
  have hi' : i ∈ (sweepRunM sch ω d st0).st.activeSet := by
    rw [mem_act] at hi ⊢
    rwa [(hs i).1]
  change (if i ∈ (sweepRunM sch ω d st0).st.activeSet then (sweepRunM sch ω d st0).mass i else 0) * H.clock s = H.clock (s + 1)
  rw [ite_eq_left hi', hq i hi', H.clock_succ s]

end Sweep

end

end Anderson3D.AugSweep
