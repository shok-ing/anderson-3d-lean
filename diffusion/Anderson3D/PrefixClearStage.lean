import Anderson3D.PrefixClearAnchor
import Anderson3D.PrefixLimSize

/-!
# The numbers of a clearing stage along the approach

* `CtxNums.congr_clock` : the clock may be changed off a set which the filters do not see.
* `stageNums_of` : `StageNums` for the members of an approach, at every stage. The four radii are chosen first; they depend neither on the
  sample nor on the factor.
-/

namespace Anderson3D.PrefixClear

open Filter Topology Set Anderson3D Anderson3D.PrefixTree

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ}

lemma CtxNums.congr_clock {t t' lam tf Ab cD Ci : ℝ → X → ℝ} (h : CtxNums l C t lam tf Ab cD Ci)
    (he : ∀ κ ∈ C, ∀ᶠ x in l κ, t κ x = t' κ x) : CtxNums l C t' lam tf Ab cD Ci where
  t := h.t.congr he
  t0 κ hκ := let ⟨c, hc, h1⟩ := h.t0 κ hκ; ⟨c, hc, by filter_upwards [h1, he κ hκ] with x g e; rwa [← e]⟩
  cD κ hκ := let ⟨c, hc, h1⟩ := h.cD κ hκ; ⟨c, hc, by filter_upwards [h1, he κ hκ] with x g e; rwa [← e]⟩
  lam := h.lam
  gap κ hκ := let ⟨c, hc, h1⟩ := h.gap κ hκ; ⟨c, hc, by filter_upwards [h1, he κ hκ] with x g e; rwa [← e]⟩
  tf := h.tf
  Ab := h.Ab
  late := h.late.congr fun κ hκ => (he κ hκ).mono fun x e => by rw [e]
  J := h.J.congr fun κ hκ => (he κ hκ).mono fun x e => by rw [e]
  N := h.N.congr fun κ hκ => (he κ hκ).mono fun x e => by rw [e]
  Mi := h.Mi.congr fun κ hκ => (he κ hκ).mono fun x e => by rw [e]
  Mc := h.Mc.congr fun κ hκ => (he κ hκ).mono fun x e => by rw [e]
  hop := h.hop.congr fun κ hκ => (he κ hκ).mono fun x e => by rw [e]
  s4 m := (h.s4 m).congr fun κ hκ => (he κ hκ).mono fun x e => by rw [e]
  s5 m := (h.s5 m).congr fun κ hκ => (he κ hκ).mono fun x e => by rw [e]
  s9 m := (h.s9 m).congr fun κ hκ => (he κ hκ).mono fun x e => by rw [e]
  sr m := (h.sr m).congr fun κ hκ => (he κ hκ).mono fun x e => by rw [e]
  sT m := (h.sT m).congr fun κ hκ => (he κ hκ).mono fun x e => by rw [e]

end Anderson3D.PrefixClear

namespace Anderson3D.PrefixStage

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.GapA.Sched Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.Multiscale Anderson3D.VarStep
open Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.HeatExec Anderson3D.PrefixClear
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {D N : ℕ} {β σ t₁ : ℝ}

/-- The constant of the clearing decision is the same for all members. -/
lemma Mem.C₅_eq (x : Mem ha hab hb D N β σ t₁) : x.d.p.C₅ = 1 / 5 := x.unif.fixed.C₅_eq

/-- **The numbers of the clearing step of stage `s`** for the members of an approach. -/
theorem stageNums_of {qs : ℝ} {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} (h : Approach l C qs) (s : ℕ) :
    ∃ ρ rc ri rn : ℕ, StageNums (P := fun _ x => x.d.p.P ha hab hb) l C (bandU a b) (bandV a b) (fun _ x => x.d.H)
      (fun _ x => stg s x) (fun _ x => x.d.p.B0) (fun _ x => x.d.p.C₅) σ ρ rc ri rn := by
  obtain ⟨rc, ri, rn, ρ, hr⟩ := boxRadii_of h s
  have he : ∀ κ ∈ C, ∀ᶠ x in l κ, x.d.H.clock (s + 1) = x.d.H.clock ((stg s x).val + 1) := fun κ hκ =>
    (h.stg_ev s hκ).mono fun x e => by rw [e]
  exact ⟨ρ, rc, ri, rn,
    { sub := fun κ hκ => lt_trans (by norm_num : (0 : ℝ) < 15 / 16) (h.sub hκ).1
      fac := h.kap
      hu := fun _ _ => .of_forall fun _ => rfl
      hv := fun _ _ => .of_forall fun _ => rfl
      hσ := fun _ _ => .of_forall fun x => x.sigma
      B0 := stable_of_eq Freedman.BPar fun _ _ => .of_forall fun x => x.B0_eq
      nums := (ctxNums_of h s).congr_clock he
      K := (TameOn.const (1 / 5 : ℝ)).congr fun _ _ => .of_forall fun x => x.C₅_eq.symm
      K0 := .of_forall fun _ _ => ⟨1 / 5, by norm_num, .of_forall fun x => x.C₅_eq.ge⟩
      rad := fun κ hκ => by
        filter_upwards [hr κ hκ, he κ hκ] with x g e
        unfold PrefixRule.clearRad
        rw [← e]
        exact g
      nu := fun m => by
        obtain ⟨p, hp⟩ := coreBound_of h s m
        exact stable_of_eq p fun κ hκ => by filter_upwards [hp κ hκ, he κ hκ] with x g e; rw [← e]; exact g
      J := stable_of_eq true fun κ hκ => by
        filter_upwards [h.clear_ev s hκ, h.stg_ev s hκ] with x g e
        rw [e]
        exact decide_eq_true g
      big := fun n κ hκ => (h.L κ hκ).eventually_gt_atTop n }⟩

end

end Anderson3D.PrefixStage
