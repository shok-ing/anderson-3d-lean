import Anderson3D.GapALegalFormBox
import Anderson3D.GapALegalFormElim

/-!
# Part A, O1: the energy record of one deletion step

`boxStep_of_pull`: the predicate `BoxStep` for a deletion step of a tile, from the description of the
global weights on the box (`BoxPull`, before and after the step) and the invertibility of the block of
the deleted ports in the energy form.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec
open AndersonTools TrialUpdates
open scoped Matrix

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {A₀ : Finset (Torus3D H.L)}

lemma portWt_supp {M : MassState H.L} {p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}}
    (h : portWt (P := P) A₀ M p p' ≠ 0) : p ∈ portAlive A₀ M ∧ p' ∈ portAlive A₀ M :=
  portF_supp fun h0 => h (by unfold portWt; rw [h0, mul_zero])

lemma portWt_nonneg {M : MassState H.L} (hp : ∀ i ∈ M.act, 0 ≤ massP M i)
    (p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) : 0 ≤ portWt (P := P) A₀ M p p' := by
  by_cases h : portWt (P := P) A₀ M p p' = 0
  · rw [h]
  · obtain ⟨h1, h2⟩ := portWt_supp h
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hp _ (alive_act h1)))
      (mul_nonneg (Real.sqrt_nonneg _) (hp _ (alive_act h2)))) (portF_nonneg _ _ _ _)

lemma portWt_symm (hL : 3 ≤ H.L) (M : MassState H.L) (p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) :
    portWt (P := P) A₀ M p' p = portWt (P := P) A₀ M p p' := by
  have h1 : ∀ x y, massK M y x = massK M x y := fun x y => by
    unfold massK
    by_cases h : x = y
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), M.res_symm hL y x]; ring
  have h2 : portK A₀ P.w P.q M p' p = portK A₀ P.w P.q M p p' := by
    unfold portK
    simp only [Matrix.of_apply]
    rw [h1]
    by_cases h : p ∈ portAlive A₀ M ∧ p' ∈ portAlive A₀ M
    · rw [ite_eq_left h, ite_eq_left h.symm]; ring
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
  unfold portWt portF
  simp only [Matrix.of_apply]
  rw [h2]; ring

section Step

variable {e : Torus3D H.L → ℝ} {a0 : PortIdx T} {st pre : TileExecState P H T}
  {V : Finset (PortIdx T)} {Z : Finset (Torus3D H.L)}

lemma boxG_nonneg (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) : 0 ≤ boxG T e p := by
  unfold boxG; split_ifs
  · exact sq_nonneg _
  · exact le_rfl

lemma boxL_of (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) (h : portSiteOf p ∈ T.Q_0) :
    boxL T a0 p = liftPort T p h := dite_eq_left h

/-- The weights of the record are the new weights minus the reduced old ones. -/
lemma stepW_eq (hZ : StepData st pre V Z) (hI : SlotInv T e st) (hsym : ∀ a b, GapAPre.portW T st b a = GapAPre.portW T st a b)
    (a b : PortIdx T) :
    stepW T st pre V a b = GapAPre.portW T pre a b - redW V (GapAPre.portW T st) a b := by
  have hdead : ∀ a, ¬ (0 < tilePortMass2 T pre a ∧ a ∉ V) → tilePortMass2 T pre a = 0 ∧
      ((∀ b, redW V (GapAPre.portW T st) a b = 0) ∧ ∀ b, redW V (GapAPre.portW T st) b a = 0) := by
    intro a ha
    by_cases hV : a ∈ V
    · exact ⟨by rw [hZ.mass, ite_eq_left hV], fun b => by unfold redW; simp [hV],
        fun b => by unfold redW; simp [hV]⟩
    · have h0 : ¬ 0 < tilePortMass2 T pre a := fun h => ha ⟨h, hV⟩
      have h1 : tilePortMass2 T pre a = tilePortMass2 T st a := by rw [hZ.mass, ite_eq_right hV]
      have h2 : tilePortMass2 T st a = 0 := le_antisymm (by rw [← h1]; exact not_lt.1 h0) (hI.mass2_nn a)
      exact ⟨h1.trans h2, redW_zero hsym fun b => GapAPre.portW_zero (Or.inl h2)⟩
  unfold stepW GapAPre.recW2
  by_cases h : (0 < tilePortMass2 T pre a ∧ a ∉ V) ∧ (0 < tilePortMass2 T pre b ∧ b ∉ V)
  · rw [ite_eq_left h]
    unfold redW
    rw [ite_eq_left ⟨h.1.2, h.2.2⟩]
    unfold tileSchur; ring
  · rw [ite_eq_right h]
    rcases not_and_or.1 h with h1 | h1
    · obtain ⟨g1, g2, -⟩ := hdead a h1
      rw [GapAPre.portW_zero (Or.inl g1), g2, sub_zero]
    · obtain ⟨g1, -, g2⟩ := hdead b h1
      rw [GapAPre.portW_zero (Or.inr g1), g2, sub_zero]

/-- **The energy record of a deletion step.** -/
theorem boxStep_of_pull (hL : 3 ≤ H.L) (hZ : StepData st pre V Z) (hKQ : T.K_0 ⊆ T.Q_0)
    (hGt : st.fullGᵀ = st.fullG) (hGt' : pre.fullGᵀ = pre.fullG)
    (hI : SlotInv T e st) (hI' : SlotInv T e pre)
    (hr : ∀ i ∈ st.curSt.activeSet, 0 ≤ (st.curSt.site i).rExact.im)
    (hp : ∀ i ∈ (ofExec T st).act, 0 ≤ massP (ofExec T st) i)
    (h0 : BoxPull A₀ T e a0 st) (h1 : BoxPull A₀ T e a0 pre)
    (hdet : IsUnit (elimB V (GapAPre.portW T st)).det) : BoxStep A₀ T e a0 st pre V := by
  classical
  intro f v c
  have hsym := GapAPre.portW_symm (T := T) hGt
  have hsym' := GapAPre.portW_symm (T := T) hGt'
  have hE := elimAt_of_det hsym (GapAPre.portW_nonneg hr) hdet
  set S' := portAlive A₀ (ofExec T pre) with hS'
  set D := stepDel A₀ (ofExec T st) (ofExec T pre) with hDdef
  set w0 := portWt (P := P) A₀ (ofExec T st) with hw0
  set w1 := portWt (P := P) A₀ (ofExec T pre) with hw1
  have hD : ∀ p, p ∈ D ↔ p ∈ portAlive A₀ (ofExec T st) ∧ p ∉ S' := fun p => by
    rw [hDdef]; unfold stepDel; rw [Finset.mem_sdiff]
  have hact : (ofExec T st).act = st.curSt.activeSet := ofAcc_act _ _ _
  have hact' : (ofExec T pre).act = pre.curSt.activeSet := ofAcc_act _ _ _
  have hDQ : D ⊆ boxQ A₀ T := fun p hpD => by
    obtain ⟨g1, g2⟩ := (hD p).1 hpD
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_contra hc
    have hz : portSiteOf p ∉ Z := fun h => hc (hKQ (hZ.Z_K0 h))
    obtain ⟨k1, k2⟩ := hZ.off _ hz
    refine g2 (mem_portAlive.2 ?_)
    have g3 := mem_portAlive.1 g1
    have ha : portSiteOf p ∈ (ofExec T pre).act := by
      have := alive_act g1
      rw [hact, mem_actSet] at this
      rw [hact', mem_actSet, k1]; exact this
    have hm : (ofExec T pre).mass (portSiteOf p) = (ofExec T st).mass (portSiteOf p) :=
      ofAcc_mass_of_eq (by rw [k1]) k2
    rcases p with p | p
    · exact ⟨ha, hm.trans g3.2⟩
    · exact ha
  have hlift : ∀ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}, boxG T e p ≠ 0 →
      ∃ _ : portSiteOf p ∈ T.Q_0, liftGam T e p ≠ 0 := fun p h => by
    unfold boxG at h
    by_cases hQ : portSiteOf p ∈ T.Q_0
    · rw [ite_eq_left hQ] at h
      exact ⟨hQ, fun h0 => h (by rw [h0]; simp)⟩
    · rw [ite_eq_right hQ] at h; exact absurd rfl h
  have hloc0 : locW (boxQ A₀ T) w0 = pullW (boxL T a0) (boxG T e) (GapAPre.portW T st) := by
    funext p p'; exact h0.pull p p'
  have hloc1 : locW (boxQ A₀ T) w1 = pullW (boxL T a0) (boxG T e) (GapAPre.portW T pre) := by
    funext p p'; exact h1.pull p p'
  set R := redW V (GapAPre.portW T st) with hR
  have hcond : ∀ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}, boxG T e p ≠ 0 → p ∈ (S' : Set _) ∨
      boxL T a0 p ∈ V ∨ ∀ b, GapAPre.portW T st (boxL T a0 p) b = 0 := fun p h => by
    obtain ⟨hQ, hg⟩ := hlift p h
    by_cases hal : p ∈ S'
    · exact Or.inl hal
    · right
      rw [boxL_of p hQ]
      have h3 := ((alive_lift hI' p hQ).2 hal).resolve_left hg
      by_cases hV : liftPort T p hQ ∈ V
      · exact Or.inl hV
      · right
        rw [hZ.mass, ite_eq_right hV] at h3
        have h4 := le_antisymm (not_lt.1 h3) (hI.mass2_nn _)
        exact fun b => GapAPre.portW_zero (Or.inl h4)
  have hcond' : ∀ p ∈ (S' : Set ({i // i ∈ A₀} ⊕ {i // i ∈ A₀})), boxG T e p = 0 ∨ boxL T a0 p ∉ V := by
    intro p hpS
    by_cases hQ : portSiteOf p ∈ T.Q_0
    · right
      rw [boxL_of p hQ]
      intro hV
      have h3 := ((alive_lift hI' p hQ).1 hpS).1
      rw [hZ.mass, ite_eq_left hV] at h3
      exact lt_irrefl _ h3
    · exact Or.inl (ite_eq_right hQ)
  obtain ⟨t1, t2⟩ := trace_local_global (w := w0) (portWt_nonneg hp) (portWt_symm hL _) (S' := S')
    (Q := boxQ A₀ T) (V := D) hDQ (Finset.disjoint_left.2 fun p h h' => ((hD p).1 h).2 h')
    (fun p p' h => by
      obtain ⟨g1, g2⟩ := portWt_supp h
      exact ⟨(em (p ∈ S')).imp id fun g => (hD p).2 ⟨g1, g⟩,
        (em (p' ∈ S')).imp id fun g => (hD p').2 ⟨g2, g⟩⟩)
    f (T := dirE (pullW (boxL T a0) (boxG T e) R) f)
    (fun g hg => by
      rw [hloc0]
      exact box_trace_low hsym (GapAPre.portW_nonneg hr) boxG_nonneg h0.fib hE hcond hg)
    (by
      obtain ⟨g, hg, hg'⟩ := box_trace_up hsym h0.fib hE hcond' f
      exact ⟨g, hg, by rw [hloc0]; exact hg'⟩) c
  refine ⟨trForm S' (dirE w0) f - (dirE (pullW (boxL T a0) (boxG T e) R) f + dirE (farW (boxQ A₀ T) D w0) f),
    by linarith, by linarith, ?_⟩
  -- the new form: box and far edges
  have hsplit : dirE w1 f = dirE (locW (boxQ A₀ T) w1) f + dirE (farW (boxQ A₀ T) D w1) f := by
    unfold dirE
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p' _ => ?_
    unfold locW farW
    by_cases hQ : p ∈ boxQ A₀ T ∧ p' ∈ boxQ A₀ T
    · rw [ite_eq_left hQ, ite_eq_left (Or.inl hQ)]; ring
    · rw [ite_eq_right hQ]
      by_cases hc : p ∈ D ∨ p' ∈ D
      · rw [ite_eq_left (Or.inr hc)]
        have : w1 p p' = 0 := by
          by_contra h
          obtain ⟨g1, g2⟩ := portWt_supp h
          exact hc.elim (fun h => ((hD p).1 h).2 g1) fun h => ((hD p').1 h).2 g2
        rw [this]; ring
      · rw [ite_eq_right (not_or.2 ⟨hQ, hc⟩)]; ring
  -- the box part
  have hbox : dirE (pullW (boxL T a0) (boxG T e) (GapAPre.portW T pre)) f -
      dirE (pullW (boxL T a0) (boxG T e) R) f =
        GapAPre.gForm (stepW T st pre V) (boxF T e a0 f v) + stepVar T e a0 st pre f := by
    rw [fib_dirE hsym' h1.fib, fib_dirE (redW_symm hsym) (fibOK_red hsym h0.fib)]
    have g1 : GapAPre.gForm (stepW T st pre V) (boxF T e a0 f v) =
        dirE (GapAPre.portW T pre) (fibAvg (boxL T a0) (boxG T e) f) -
          dirE R (fibAvg (boxL T a0) (boxG T e) f) := by
      have g2 : GapAPre.gForm (stepW T st pre V) (boxF T e a0 f v) =
          dirE (stepW T st pre V) (fibAvg (boxL T a0) (boxG T e) f) := by
        refine dirE_congr fun a b hab => ?_
        have g3 : ∀ a, (∃ b, stepW T st pre V a b ≠ 0 ∨ stepW T st pre V b a ≠ 0) →
            boxF T e a0 f v a = fibAvg (boxL T a0) (boxG T e) f a := fun a ⟨b, hb⟩ => by
          refine ite_eq_left ?_
          rcases h1.fib a with g4 | g4
          · exact g4
          rcases h0.fib a with g5 | g5
          · exact g5
          obtain ⟨g6, g7⟩ := redW_zero (V := V) hsym g5.1
          rcases hb with hb | hb
          · exact absurd (by rw [stepW_eq hZ hI hsym, g4.1, g6, sub_zero]) hb
          · exact absurd (by rw [stepW_eq hZ hI hsym, g4.2, g7, sub_zero]) hb
        exact ⟨g3 a ⟨b, Or.inl hab⟩, g3 b ⟨a, Or.inr hab⟩⟩
      rw [g2]
      unfold dirE
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [stepW_eq hZ hI hsym]; ring
    have g8 : stepVar T e a0 st pre f =
        ∑ a, fibVar (boxL T a0) (boxG T e) f a * ∑ b, GapAPre.portW T pre a b -
          ∑ a, fibVar (boxL T a0) (boxG T e) f a * ∑ b, R a b := by
      rw [← Finset.sum_sub_distrib]
      unfold stepVar
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_sub]
      congr 1
      by_cases ha : 0 < tilePortMass2 T pre a
      · have hV : a ∉ V := fun hV => by
          rw [hZ.mass, ite_eq_left hV] at ha; exact lt_irrefl _ ha
        rw [ite_eq_left ha, hE.2.2.2 a hV]; rfl
      · rw [ite_eq_right ha, ← Finset.sum_sub_distrib]
        refine (Finset.sum_eq_zero fun b _ => ?_).symm
        rw [← stepW_eq hZ hI hsym]
        unfold stepW GapAPre.recW2
        exact ite_eq_right fun h => ha h.1.1
    rw [g1, g8]; ring
  change dirE w1 f - trForm S' (dirE w0) f = _
  unfold stepFar
  rw [hsplit, hloc1]
  linarith

end Step

end

end Anderson3D.GapALegalForm
