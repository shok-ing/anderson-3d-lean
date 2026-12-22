import Anderson3D.PrefixRuleGap
import Anderson3D.PrefixStageForms

/-!
# The gap of the converted sites, for the members of a family of horizons

* `Mem.gap` : at one horizon, before every colour of a late stage `s ≥ 1`, an auxiliary site which is not pending has
  `√(1-β) σ / 2 ≤ |a|`. The bound does not depend on the horizon.
* `Approach.gap` : the same in the form of the last hypothesis of `PrefixRule.stable_sread`.
-/

namespace Anderson3D.PrefixStage

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.GapA.Sched Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.Multiscale Anderson3D.VarStep
open Anderson3D.PrefixTree Anderson3D.PrefixCommit Anderson3D.PrefixLim Anderson3D.PrefixRule
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {D N : ℕ} {β σ t₁ : ℝ}

/-- The state before the colour `g` of the stage `s`, from the state `p`, as in `SweepLaw`. -/
abbrev Mem.colAt (x : Mem ha hab hb D N β σ t₁) (ω : x.d.Om) (s : Fin x.d.H.m) (p : Pr x.d.H) (g : ℕ) : Pr x.d.H :=
  colPre (schedLoc (privFam x.d.I) (aPass3 x.d.p.Cin) s ((stdStored x.d.I (x.d.p.q * crB a b) x.d.p.D x.d.p.D).tsub s))
    (bandU a b) (bandV a b) ω (x.d.I.grid s).colour p g

lemma sched_order {P : ScaleParams} {H : HorizonConfig P} (I : SchedInp P H) (A : ℝ) (s : Fin H.m) :
    (sched (privFam I) A stageSign s).order = colourOrder (I.grid s).colour := colourOrder_castLE I.hNc (I.grid s).colour

/-- **The gap at one horizon.** -/
theorem Mem.gap (x : Mem ha hab hb D N β σ t₁) (ω : x.d.Om) {s : ℕ} (hs : s < x.d.H.m) (hs1 : 1 ≤ s)
    (hl : x.d.H.lam > x.d.H.clock s ^ Freedman.aPar) {E : ℝ} (hE : E ∈ Ioo (bandU a b) (bandV a b)) (g : ℕ)
    (i : Torus3D x.d.H.L) :
    let r := (x.colAt ω ⟨s, hs⟩ (x.d.run (bandU a b) (bandV a b) ω s) g).2 E i
    r.site.kind = .auxiliary → r.site.pending = false → Real.sqrt (1 - β) * σ / 2 ≤ |r.site.a| := by
  intro r hk hp
  have h1 : Real.sqrt x.z.P.w * x.z.σ / 2 ≤ |r.site.a| :=
    run_gap_col (x.extra.viol.rows x.z) (E := E) hE ω s hs hs1 hl (x.z.I.grid ⟨s, hs⟩).colour (sched_order x.z.I _ ⟨s, hs⟩) g i hk hp
  refine le_trans ?_ h1
  have h2 : 1 - β ≤ x.z.P.w := by
    change 1 - β ≤ 1 - x.c.k.q
    linarith [x.q_lt]
  rw [x.sigma]
  have h3 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2) x.sigma_pos.le
  linarith

variable {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} {qs : ℝ}

/-- **The gap along the approach**, for a family of sites `y`. The number does not depend on `κ`. -/
theorem Approach.gap (h : Approach l C qs) {s : ℕ} {c : ShapeConst} (hS : StageShape l C (fun _ x => x.d.I) (fun _ x => stg s x) c)
    (ω : Smp ha hab hb D N β σ t₁) {E : ℝ} (hE : E ∈ Ioo (bandU a b) (bandV a b)) (g : ℕ)
    (y : ∀ (_ : ℝ) (x : Mem ha hab hb D N β σ t₁), Torus3D x.d.H.L) :
    ∀ κ ∈ C, ∃ δ > 0, ∀ᶠ x in l κ, (c.late && decide (1 ≤ s)) = true →
      ((x.colAt (ω κ x) (stg s x) (runAt ω s κ x) g).2 E (y κ x)).site.kind = .auxiliary →
      ((x.colAt (ω κ x) (stg s x) (runAt ω s κ x) g).2 E (y κ x)).site.pending = false →
      δ ≤ |((x.colAt (ω κ x) (stg s x) (runAt ω s κ x) g).2 E (y κ x)).site.a| := by
  intro κ hκ
  refine ⟨Real.sqrt (1 - β) * σ / 2, half_pos (mul_pos (Real.sqrt_pos.2 (by linarith [h.β_lt])) h.σ_pos), ?_⟩
  filter_upwards [hS.late κ hκ, (h.m κ hκ).eventually_gt_atTop s] with x h1 h2 h3
  rw [Bool.and_eq_true, decide_eq_true_iff] at h3
  rw [h3.1, decide_eq_true_iff] at h1
  rw [stg_val h2] at h1 ⊢
  exact x.gap (ω κ x) h2 h3.2 h1 hE g (y κ x)

end

end Anderson3D.PrefixStage
