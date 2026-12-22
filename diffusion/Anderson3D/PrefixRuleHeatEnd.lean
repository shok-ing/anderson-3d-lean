import Anderson3D.PrefixRuleHeatStep

/-!
# Translation of the heat process: followed branch, cuts, acceptance, decision

* `heatFinal_sh`: the followed branch of the translated context.
* `heatCuts_sh`: equal energy cuts.
* `accept_sh`, `ctxDec_sh`: the test at the end, and the decision, translated.
-/

namespace Anderson3D.PrefixRule

open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.StageTrans Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores Anderson3D.HeatDynamics Anderson3D.HeatExec Anderson3D.ResetGeom Anderson3D.GapBIn
open AndersonTools AndersonTools.Traces AndersonTools.Freedman
open scoped BigOperators Matrix ComplexOrder

noncomputable section

variable {L : ℕ} [NeZero L] (d : Torus3D L) {ctx : HeatExecCtx L}

/-! ## The followed address -/

section Addr

variable (hB : SmallS ctx.D.inp.B) {ω : Replies ctx} {ω' : Replies (ctxSh d ctx)} (hω : ∀ x, ω' (eX d ctx x) = ω x)

lemma initIvl_sh : initIvl (ctxSh d ctx) = initIvl ctx := by
  funext i
  unfold initIvl
  rw [show (ctxSh d ctx).initCells i = ctx.initCells i from congrFun (initCells_sh d ctx) i]

lemma startAddr_sh (E : ℝ) : startAddr (ctxSh d ctx) E = startAddr ctx E := by
  unfold startAddr
  rw [show pick (initIvl (ctxSh d ctx)) E = pick (initIvl ctx) E from
    congrArg (fun f : Fin ctx.M_init → Option (ℝ × ℝ) => pick f E) (initIvl_sh d)]
  rfl

include hB hω

lemma nextAddr_sh (E : ℝ) (a : Addr ctx) : nextAddr (ctxSh d ctx) ω' E a = nextAddr ctx ω E a := by
  unfold nextAddr
  rw [show richRun (ctxSh d ctx) a (ctxSh d ctx).N ω' = _ from run_sh d hB a hω ctx.N]
  have h1 : childSlot (ctxSh d ctx) (stSh d (richRun ctx a ctx.N ω)) E = childSlot ctx (richRun ctx a ctx.N ω) E := rfl
  have h2 : ∀ (l : ℕ) (o : Option (Fin ctx.M_child)), setSlot (ctxSh d ctx) a l o = setSlot ctx a l o := fun l o => by
    cases o <;> rfl
  exact (congrArg _ h1).trans (h2 _ _)

theorem heatAddr_sh (E : ℝ) : heatAddr (ctxSh d ctx) ω' E = heatAddr ctx ω E := by
  unfold heatAddr
  rw [startAddr_sh]
  exact congrArg (fun f : Addr ctx → Addr ctx => f^[ctx.J_max] (startAddr ctx E))
    (funext fun a => nextAddr_sh d hB hω E a)

/-- **Final state of the followed branch.** -/
theorem heatFinal_sh (E : ℝ) : heatFinal (ctxSh d ctx) ω' E = stSh d (heatFinal ctx ω E) := by
  unfold heatFinal
  rw [heatAddr_sh d hB hω]
  exact run_sh d hB _ hω _

/-- **Equal energy cuts.** -/
theorem heatCuts_sh : heatCuts (ctxSh d ctx) ω' = heatCuts ctx ω := by
  ext c
  rw [mem_heatCuts, mem_heatCuts]
  refine and_congr Iff.rfl (not_congr ?_)
  unfold LocConst
  simp only [heatAddr_sh d hB hω]
  exact Iff.rfl

end Addr

/-! ## The test at the end -/

omit [NeZero L] in
lemma sum_sh {E : Type*} [AddCommMonoid E] (S : Finset (Torus3D L)) {f f' : Torus3D L → E}
    (h : ∀ x, f' (x + d) = f x) : ∑ x ∈ sh d S, f' x = ∑ x ∈ S, f x :=
  (Finset.sum_map S (addRightEmbedding d) f').trans (Finset.sum_congr rfl fun x _ => h x)

variable (r : RichHeatState ctx)

lemma survivors_sh : survivors (stSh d r) = sh d (survivors r) := by
  unfold survivors; rw [T_sh]; exact surv_sh d ctx r.T_ext

lemma extChange_sh (E : ℝ) (i j : Torus3D L) : extChange (stSh d r) E (i + d) (j + d) = extChange r E i j := by
  classical
  unfold extChange
  have hp : ∀ x y, preInv (stSh d r) E (eQ d ctx x) (eQ d ctx y) = preInv r E x y := fun x y => by
    unfold preInv
    rw [show (cutSchrodingerMat L (ctxSh d ctx).D.inp.Q (stSh d r).yCur E)⁻¹ = _ from cutInv_sh d _ _ _]
    exact shG_eqv d _ x y
  have he : ∀ x y, entryInv (ctxSh d ctx) E (eQ d ctx x) (eQ d ctx y) = entryInv ctx E x y := fun x y => by
    unfold entryInv
    rw [show (cutSchrodingerMat L (ctxSh d ctx).D.inp.Q (ctxSh d ctx).D.inp.y0 E)⁻¹ = _ from cutInv_sh d _ _ _]
    exact shG_eqv d _ x y
  have hm : ∀ x, x + d ∈ survivors (stSh d r) ↔ x ∈ survivors r := fun x => by rw [survivors_sh]; exact mem_sh d
  by_cases h : i ∈ survivors r ∧ j ∈ survivors r
  · rw [dite_eq_left h, dite_eq_left ⟨(hm i).2 h.1, (hm j).2 h.2⟩, ← hp, ← he]; rfl
  · rw [dite_eq_right h, dite_eq_right fun h' => h ⟨(hm i).1 h'.1, (hm j).1 h'.2⟩]

lemma extTest_sh (C : ℝ) : ExtTest (stSh d r) C ↔ ExtTest r C := by
  have hE : ∀ i j, extChange (stSh d r) (stSh d r).E_cur (i + d) (j + d) = extChange r r.E_cur i j :=
    extChange_sh d r r.E_cur
  have hs : ∀ (n : ℕ) i, ∑ j ∈ (ctxSh d ctx).D.inp.A0, ‖extChange (stSh d r) (stSh d r).E_cur (i + d) j‖ ^ n =
      ∑ j ∈ ctx.D.inp.A0, ‖extChange r r.E_cur i j‖ ^ n := fun n i => sum_sh d _ fun j => by rw [hE]
  have hA := sh_sh d ctx.D.inp.A0
  have e1 := hA.forall_iff (p := fun i => ∀ j ∈ ctx.D.inp.A0,
      ctx.D.inp.κ.val * ((1 + (torusL1Dist L i j : ℝ)) ^ betaPar * ‖extChange r r.E_cur i j‖) ≤
        C * ctx.D.inp.t ^ (sPar / 2)) (p' := fun i => ∀ j ∈ (ctxSh d ctx).D.inp.A0,
      (ctxSh d ctx).D.inp.κ.val * ((1 + (torusL1Dist L i j : ℝ)) ^ betaPar *
        ‖extChange (stSh d r) (stSh d r).E_cur i j‖) ≤ C * (ctxSh d ctx).D.inp.t ^ (sPar / 2))
      fun i => hA.forall_iff fun j => by rw [hE, l1_shift]; exact Iff.rfl
  have e2 := hA.forall_iff (p := fun i => ctx.D.inp.κ.val * Real.sqrt (ctx.D.inp.t *
      ∑ j ∈ ctx.D.inp.A0, ‖extChange r r.E_cur i j‖ ^ 2) ≤ C * ctx.D.inp.t ^ (sPar / 2))
      (p' := fun i => (ctxSh d ctx).D.inp.κ.val * Real.sqrt ((ctxSh d ctx).D.inp.t *
        ∑ j ∈ (ctxSh d ctx).D.inp.A0, ‖extChange (stSh d r) (stSh d r).E_cur i j‖ ^ 2) ≤
          C * (ctxSh d ctx).D.inp.t ^ (sPar / 2)) fun i => by rw [hs]; exact Iff.rfl
  have e3 := hA.forall_iff (p := fun i => ctx.D.inp.κ.val * Real.sqrt (Real.sqrt (ctx.D.inp.t ^ 2 *
      ∑ j ∈ ctx.D.inp.A0, ‖extChange r r.E_cur i j‖ ^ 4)) ≤
        C * ctx.D.inp.t ^ (sPar / 2) * ctx.D.inp.t ^ ((1 + deltaPar) / 4))
      (p' := fun i => (ctxSh d ctx).D.inp.κ.val * Real.sqrt (Real.sqrt ((ctxSh d ctx).D.inp.t ^ 2 *
        ∑ j ∈ (ctxSh d ctx).D.inp.A0, ‖extChange (stSh d r) (stSh d r).E_cur i j‖ ^ 4)) ≤
          C * (ctxSh d ctx).D.inp.t ^ (sPar / 2) * (ctxSh d ctx).D.inp.t ^ ((1 + deltaPar) / 4))
      fun i => by rw [hs]; exact Iff.rfl
  have e4 : ∑ i ∈ (ctxSh d ctx).D.inp.A0, ∑ j ∈ (ctxSh d ctx).D.inp.A0,
      ‖extChange (stSh d r) (stSh d r).E_cur i j‖ ^ 2 =
        ∑ i ∈ ctx.D.inp.A0, ∑ j ∈ ctx.D.inp.A0, ‖extChange r r.E_cur i j‖ ^ 2 := sum_sh d _ fun i => hs 2 i
  have e5 : ∑ i ∈ (ctxSh d ctx).D.inp.A0, max (‖extChange (stSh d r) (stSh d r).E_cur i i‖ -
      5 / 4 * C * (ctxSh d ctx).D.inp.t ^ ((31 / 100 : ℝ) * deltaPar)) 0 ^ 2 =
        ∑ i ∈ ctx.D.inp.A0, max (‖extChange r r.E_cur i i‖ -
          5 / 4 * C * ctx.D.inp.t ^ ((31 / 100 : ℝ) * deltaPar)) 0 ^ 2 := sum_sh d _ fun i => by rw [hE]; rfl
  constructor
  · intro h
    exact ⟨e1.1 h.sp, e2.1 h.l2, e3.1 h.l4, by have := h.hs; rw [e4] at this; exact this,
      by have := h.diag; rw [e5] at this; exact this⟩
  · intro h
    exact ⟨e1.2 h.sp, e2.2 h.l2, e3.2 h.l4, by rw [e4]; exact h.hs, by rw [e5]; exact h.diag⟩

theorem accept_sh (C : ℝ) : Accept C (stSh d r) ↔ Accept C r := by
  have hc : (stSh d r).T_ext.card = r.T_ext.card := by rw [T_sh, card_sh]
  constructor
  · intro h
    exact ⟨h.done, by have := h.card; rw [hc] at this; exact this, (extTest_sh d r C).1 h.bounds⟩
  · intro h
    exact ⟨h.done, by rw [hc]; exact h.card, (extTest_sh d r C).2 h.bounds⟩

lemma group_sh : group (stSh d r) = sh d (group r) := by
  unfold group; rw [T_sh, sh_union]; rfl

/-- **Decision of the translated context.** -/
theorem ctxDec_sh (hB : SmallS ctx.D.inp.B) {ω : Replies ctx} {ω' : Replies (ctxSh d ctx)}
    (hω : ∀ x, ω' (eX d ctx x) = ω x) (C e : ℝ) :
    (ctxDec C (ctxSh d ctx) ω' e).V = sh d (ctxDec C ctx ω e).V ∧
      (ctxDec C (ctxSh d ctx) ω' e).F = sh d (ctxDec C ctx ω e).F := by
  have hf := heatFinal_sh d hB hω e
  by_cases h : Accept C (heatFinal ctx ω e)
  · rw [ctxDec_accept h, ctxDec_accept (by rw [hf]; exact (accept_sh d _ C).2 h), hf, group_sh]
    exact ⟨rfl, rfl⟩
  · rw [ctxDec_reject h, ctxDec_reject (by rw [hf]; exact fun h' => h ((accept_sh d _ C).1 h')), hf, group_sh]
    exact ⟨rfl, rfl⟩

end

end Anderson3D.PrefixRule
