import Anderson3D.PrefixCommitTrial
import Anderson3D.PrefixResetTile
import Anderson3D.PrefixZeroTrim

/-!
# The cuts of a tile are eventually constant

* `tame_diag` : the diagonal of the entering box operator of a trial converges;
* `stableOn_trim_win` : the trimmed box in the chart of the box is eventually constant;
* `cutsOn_trial` : hence the cuts of one trial in `[-8, 8]` are eventually constant;
* `cutsBand_mesh` : cuts with this form, which are mesh points, have the form `CutsBand` in the band.
-/

namespace Anderson3D.PrefixCommit

open Filter Topology Set Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.Multiscale Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixRule
open Anderson3D.AugSweep Anderson3D.GapTrans Anderson3D.ResetGeom Anderson3D.PrefixZero
open AndersonTools

noncomputable section

section Diag

variable {W : Type*} [Fintype W]
variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {s j : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)} {B : ∀ κ x, Finset (Torus3D (H κ x).L)}
  {E A : ℝ → X → ℝ} {rec : ∀ κ x, Torus3D (H κ x).L → SiteData} {mass : ∀ κ x, Torus3D (H κ x).L → ℝ}
  {sgn : ∀ κ x, Torus3D (H κ x).L → Bool} {ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)} {c : ∀ κ x, W ↪ Torus3D (H κ x).L}
  {p : ℝ → X → TrD W} {pR : ℝ → X → TrR} {t₀ : ℝ → ℝ}

/-- **The diagonal of the entering box operator converges.** -/
theorem tame_diag [∀ κ, NeBot (l κ)] (h : TrialW l C T B E A rec mass sgn ω c p pR t₀) (i : W) :
    TameOn l C fun κ x => trialDiag (T κ x) (B κ x) (rec κ x) (mass κ x) (sgn κ x) (c κ x i) := by
  classical
  have hR := h.tame_pullR
  have hk : StableOn l C fun κ x => ((locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)).curSt.site (c κ x i)).kind :=
    ((h.stable_code i).map kindC).congr fun κ _ => .of_forall fun x => (ini_kind κ x i).symm
  refine (TameOn.bind hk (G := fun k κ x => if k = .terminal then
      (((pullR (c κ x) (locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x))).a i : ℝ) : ℂ) else
      (((pullR (c κ x) (locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x))).a i : ℝ) : ℂ) -
        (((pullR (c κ x) (locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x))).m i * (pR κ x).t : ℝ) : ℂ) *
          (pullR (c κ x) (locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x))).r i) fun k =>
    TameOn.mono (tame_cond _ (tame_ofReal (hR.a i)) (tame_sub (tame_ofReal (hR.a i))
      (tame_mul (tame_ofReal (tame_mul (hR.m i) h.pR.t)) (hR.r i)))) fun κ hκ => hκ.1).congr fun κ hκ => ?_
  filter_upwards [h.win κ hκ] with x hx
  change _ = mixedDiag (T κ x).t (locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)).curSt
    (locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)).portMass (c κ x i)
  have ht : (T κ x).t = (pR κ x).t := hx.t
  unfold mixedDiag pullR
  dsimp only
  rw [ht]
  generalize ((locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)).curSt.site (c κ x i)).kind = k
  cases k <;> rfl

end Diag

section Family

variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {I : ∀ κ x, SchedInp (P κ x) (H κ x)} {s : ∀ κ x, Fin (H κ x).m} {c : ShapeConst} {w : Fin 3 → ℤ}
  {r : ∀ κ x, Torus3D (H κ x).L → SRec} {A E : ℝ → X → ℝ}

/-- **The trimmed box in the chart.** -/
theorem stableOn_trim_win (hS : StageShape l C I s c) (hw : ∀ a, 0 ≤ w a)
    (hr : ∀ z ∈ nbox c w, StableOn l C fun κ x => (r κ x (chartF I s κ x z)).site.kind) (aux : Bool)
    (mass : ∀ κ x, Torus3D (H κ x).L → ℝ) (sgn : ∀ κ x, Torus3D (H κ x).L → Bool) :
    StableOn l C fun κ x (i : Win c w) => decide (chartF I s κ x i.1 ∈ trimBox (boxF I s w κ x)
      (locInit (cfgF I s w aux κ x) (boxF I s w κ x) 0 (entRec I s w r aux κ x) (mass κ x) (sgn κ x)).curSt) := by
  classical
  have hsh := fun κ (hκ : κ ∈ C) => hS.tile hw (nbox c w) hκ
  refine stableOn_trim_init (T := cfgF I s w aux) (B := boxF I s w) (f := fun κ x (i : Win c w) => chartF I s κ x i.1)
    hS.L_top ?_ ?_ (adj_win hS hw) (cov_win hS hw)
  · refine (stableOn_const fun i : Win c w => decide (i.1 ∈ enlZ (tileZ c.b w) c.box)).congr fun κ hκ =>
      (hsh κ hκ).mono fun x hx => funext fun i => decide_eq_decide.2 (mem_box_win (hx false) i.2).symm
  · refine StableOn.pi fun i => ((hr i.1 i.2).map fun k => decide (i.1 ∈ enlZ (tileZ c.b w) c.box ∧ k = .terminal)).congr
      fun κ hκ => (hsh κ hκ).mono fun x hx => decide_eq_decide.2 ?_
    rw [entRec_kind]
    exact and_congr_left fun _ => (mem_box_win (hx false) i.2).symm

/-- **What the cuts need of the parameters**: the damping, the factor, the resolution `δ` and the number `K` of levels. -/
structure CutOn (l : ℝ → Filter X) (C : Set ℝ) (H : ∀ κ x, HorizonConfig (P κ x)) (s : ∀ κ x, Fin (H κ x).m) (K : ℝ → X → ℕ)
    (δ : ℝ → X → ℝ) : Prop where
  damp : ∀ κ ∈ C, ∃ c₀ > 0, Tendsto (fun x => (P κ x).q * (H κ x).clock (s κ x).val * ((P κ x).c_r / 2)) (l κ) (𝓝 c₀)
  fac : ∀ κ ∈ C, ∀ᶠ x in l κ, (H κ x).κ.val = κ
  res : TameOn l C δ
  res_low : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, c ≤ δ κ x
  lev : StableOn l C K

variable [∀ κ, NeBot (l κ)]

/-- The cuts which a step adds, in the band. -/
theorem cutsBand_mesh {u v : ℝ} {𝓔 : Set ℝ} {A : ℝ → X → Finset ℝ} (hmesh : meshSet ⊆ 𝓔) (hu : -8 ≤ u) (hv : v ≤ 8) (h : CutsOn l C A)
    (hm : ∀ κ x, MeshCuts (A κ x)) : CutsBand l C u v 𝓔 A := by
  refine StableIn.of ((h.band hu hv).stable.congr fun κ _ => Eventually.of_forall fun x => ?_) fun κ _ => .of_forall fun x c hc => ?_
  · ext c; rw [mem_bandF, Finset.mem_filter]; rfl
  · obtain ⟨h1, h2⟩ := mem_bandF.1 (Finset.mem_coe.1 hc)
    exact hmesh (hm κ x c h1 (abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩))

/-- **The cuts of one trial.** -/
theorem cutsOn_trial (hS : StageShape l C I s c) (hw : ∀ a, 0 ≤ w a) (hg : ∀ κ x, Good (I κ x) (s κ x) c w)
    (hr : ∀ z ∈ nbox c w, RecOn l C fun κ x => r κ x (chartF I s κ x z)) (aux : Bool) {t₀ : ℝ → ℝ}
    {ω : ∀ κ x, TileOmega (P κ x) (H κ x) (cfgF I s w aux κ x)} {p : ℝ → X → TrD (Win c w)} {pR : ℝ → X → TrR}
    (h : TrialW l C (cfgF I s w aux) (boxF I s w) E A (entRec I s w r aux) (fun κ x i => (r κ x i).mass)
      (fun κ x i => decide (0 < (r κ x i).site.a)) ω (fun κ x => winE (hg κ x)) p pR t₀) {K : ℝ → X → ℕ} {δ : ℝ → X → ℝ}
    (hc : CutOn l C H s K δ) :
    CutsOn l C fun κ x => trialCuts (cfgF I s w aux κ x) (boxF I s w κ x) (entRec I s w r aux κ x) (fun i => (r κ x i).mass)
      (fun i => decide (0 < (r κ x i).site.a)) (K κ x) (δ κ x) := by
  classical
  refine cutsOn_trialCuts (f := fun κ x => winE (hg κ x)) h.entry hc.damp (fun κ hκ => ?_)
    (stableOn_trim_win hS hw (fun z hz => (hr z hz).kind) aux _ _) (adj_win hS hw) (tame_diag h) h.recs.inB h.recs.kind hc.fac hc.res hc.res_low hc.lev
  filter_upwards [h.box κ hκ] with x h1
  exact ⟨(winE (hg κ x)).injective, fun z hz => h1 z (GapLoc.trimBox_sub _ _ hz)⟩

end Family

end

end Anderson3D.PrefixCommit
