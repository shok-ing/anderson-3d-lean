import Anderson3D.PrefixRuleTrialPort
import Anderson3D.PrefixRuleTrialAcc
import Anderson3D.PrefixCommitLaw

/-!
# The port tests of the trials of one tile

* `TileIn.trialX` : a trial of the tile with converging parameters satisfies `TrialX`;
* `TileIn.portLim` : `PortLim` for every trial of the tile: the first one and the retry, at every seed. The clocks need no extra
  hypothesis: `t_0 t_s = t_s ^ 2 / q ^ s`.
-/

namespace Anderson3D.PrefixCommit

open Filter Topology Set Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.GapLoc Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixRule Anderson3D.PrefixGreen
open Anderson3D.AugSweep Anderson3D.GapTrans
open AndersonTools

noncomputable section

lemma clock_zero_mul {P : ScaleParams} (H : HorizonConfig P) (n : ℕ) : H.clock n = H.clock 0 * P.q ^ n := by
  induction n with
  | zero => rw [pow_zero, mul_one]
  | succ n ih => rw [H.clock_succ, ih, pow_succ]; ring

variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ}
variable {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)} {I : ∀ κ x, SchedInp (P κ x) (H κ x)} {s : ∀ κ x, Fin (H κ x).m}
  {c : ShapeConst} {w : Fin 3 → ℤ} {r : ∀ κ x, Torus3D (H κ x).L → SRec} {A E : ℝ → X → ℝ} {s₀ : ℕ} {t₀ : ℝ → ℝ}
  {ω : ∀ κ x, TileOmega (P κ x) (H κ x) (cfgF I s w false κ x)}

section Clock

variable [∀ κ, NeBot (l κ)]

/-- The product of the clocks of the port tests converges, to positive limits. -/
theorem ClockOn.tame_mul (h : ClockOn l C H s s₀ t₀) :
    TameOn l C (fun κ x => (H κ x).clock 0 * (H κ x).clock (s κ x).val) ∧
      ∀ κ ∈ C, ∀ᶠ x in l κ, t₀ κ ^ 2 / 4 ≤ (H κ x).clock 0 * (H κ x).clock (s κ x).val := by
  have h1 : ∀ κ ∈ C, ∀ᶠ x in l κ, t₀ κ / 2 ≤ (H κ x).clock (s κ x).val := fun κ hκ =>
    ((h.t κ hκ).eventually_const_lt (show t₀ κ / 2 < t₀ κ by linarith [h.pos κ hκ])).mono fun _ hx => hx.le
  have h2 : ∀ κ x, (H κ x).clock (s κ x).val ≤ (H κ x).clock 0 := fun κ x => by
    rw [clock_zero_mul (H κ x) (s κ x).val]
    exact mul_le_of_le_one_right ((H κ x).clock_pos 0).le (pow_le_one₀ (P κ x).hq0.le (P κ x).hq_lt1.le)
  constructor
  · refine ((h.pR.t.prodMk h.pR.q).map (g := fun z : ℝ × ℝ => z.1 ^ 2 / z.2 ^ s₀) fun κ hκ y hy => ?_).congr fun κ hκ => ?_
    · refine (continuousAt_fst.pow 2).div (continuousAt_snd.pow s₀) (ne_of_gt ?_)
      have h3 : Tendsto (fun x => (pRe (P κ x) (H κ x) (s κ x).val).q ^ s₀) (l κ) (𝓝 (y.2 ^ s₀)) :=
        ((continuous_snd.tendsto y).comp hy).pow s₀
      refine lt_of_lt_of_le (half_pos (h.pos κ hκ)) (ge_of_tendsto h3 ?_)
      filter_upwards [h1 κ hκ, h.stage κ hκ] with x h4 h5
      refine h4.trans ?_
      rw [clock_zero_mul (H κ x) (s κ x).val, h5]
      exact mul_le_of_le_one_left (pow_nonneg (P κ x).hq0.le _) ((H κ x).clock_le_one 0)
    · filter_upwards [h.stage κ hκ] with x h5
      change (H κ x).clock (s κ x).val ^ 2 / (P κ x).q ^ s₀ = _
      have h6 : (P κ x).q ^ s₀ ≠ 0 := (pow_pos (P κ x).hq0 _).ne'
      rw [clock_zero_mul (H κ x) (s κ x).val, h5]
      field_simp
  · intro κ hκ
    filter_upwards [h1 κ hκ] with x h3
    have h4 := h2 κ x
    have h5 := h.pos κ hκ
    nlinarith

end Clock

/-- The base point of the chart of a stage. -/
lemma chartOf_eq {P : ScaleParams} {H : HorizonConfig P} (I : SchedInp P H) (s : Fin H.m) (v : Fin 3 → ℤ) :
    chartOf I s v = I.o s.val + red H.L v := by
  funext a
  simp [chartOf, coordChart, red]

/-- **`TrialX` for a trial of the tile.** -/
theorem TileIn.trialX (h : TileIn l C I s c w r A E s₀ t₀ ω) (hw : ∀ a, 0 ≤ w a) (hg : ∀ κ x, Good (I κ x) (s κ x) c w) {aux : Bool}
    {E' A' : ℝ → X → ℝ} (hE : TameOn l C E') {rec : ∀ κ x, Torus3D (H κ x).L → SiteData} {mass : ∀ κ x, Torus3D (H κ x).L → ℝ}
    {sgn : ∀ κ x, Torus3D (H κ x).L → Bool} {ω' : ∀ κ x, TileOmega (P κ x) (H κ x) (cfgF I s w aux κ x)}
    {p : ℝ → X → TrD (Win c w)} {pR : ℝ → X → TrR} {t₁ : ℝ → ℝ}
    (h' : TrialW l C (cfgF I s w aux) (boxF I s w) E' A' rec mass sgn ω' (fun κ x => winE (hg κ x)) p pR t₁) :
    TrialX l C (cfgF I s w aux) (boxF I s w) E' A' rec mass sgn ω' (fun κ x => winE (hg κ x)) p pR t₁ where
  base := h'
  L_top := h.shape.L_top
  adj := adj_win h.shape hw
  cov := cov_win h.shape hw
  damp := h.damp
  E := hE

variable [∀ κ, NeBot (l κ)]

/-- The factors of the run are in the range of the tests. -/
lemma TileIn.fac_mem (h : TileIn l C I s c w r A E s₀ t₀ ω) : C ⊆ Icc (15 / 16) 1 := fun κ hκ => by
  obtain ⟨x, hx⟩ := (h.fac κ hκ).exists
  rw [← hx]
  exact ⟨(H κ x).κ.lo, (H κ x).κ.hi⟩

/-- **The port records of every trial of the tile converge** as long as its tests hold. -/
theorem TileIn.portLim (h : TileIn l C I s c w r A E s₀ t₀ ω) (hw : ∀ a, 0 ≤ w a) (hg : ∀ κ x, Good (I κ x) (s κ x) c w) {aux : Bool}
    {E' A' : ℝ → X → ℝ} {rec : ∀ κ x, Torus3D (H κ x).L → SiteData} {mass : ∀ κ x, Torus3D (H κ x).L → ℝ}
    {sgn : ∀ κ x, Torus3D (H κ x).L → Bool} {ω' : ∀ κ x, TileOmega (P κ x) (H κ x) (cfgF I s w aux κ x)}
    {p : ℝ → X → TrD (Win c w)} {pR : ℝ → X → TrR} {t₁ : ℝ → ℝ}
    (h' : TrialX l C (cfgF I s w aux) (boxF I s w) E' A' rec mass sgn ω' (fun κ x => winE (hg κ x)) p pR t₁) :
    PortLim l C (cfgF I s w aux) (boxF I s w) E' A' rec mass sgn ω' := by
  classical
  intro C' hC' n hd hp
  obtain ⟨⟨N, Y, hN, hY, h1⟩, h2⟩ := h.clock.tame_mul
  choose! b₀ hb₀ using h1
  have hs : C' \ N ⊆ C := fun κ hκ => hC' hκ.1
  have hsub : enlZ (tileZ c.b w) (c.test + c.b) ⊆ nbox c w := enlZ_mono _ (by unfold ShapeConst.box; omega)
  have key := (h'.mono hs).tame_ports (hs.trans h.fac_mem) (Bs := enlZ (tileZ c.b w) (c.test + c.b))
    (c₀ := fun κ x => (I κ x).o (s κ x).val) (fun v => ⟨v.1, hsub v.2⟩) (fun κ hκ => ?_)
    (fun κ _ => .of_forall fun x v => chartOf_eq (I κ x) (s κ x) v.1) (b₀ := b₀) (hY.mono ?_) (fun κ hκ => ?_) n
    (fun κ hκ => hd κ hκ.1) fun κ hκ => hp κ hκ.1
  · exact ⟨.of_diff hN key.1, .of_diff hN key.2.1, .of_diff hN key.2.2⟩
  · filter_upwards [h.shape.tile hw (nbox c w) (hs hκ)] with x hx
    simp only [← chartOf_eq]
    exact ⟨(hx aux).Q0, (hx aux).inj.mono hsub⟩
  · rintro _ ⟨κ, hκ, rfl⟩
    exact (hb₀ κ (hs hκ) hκ.2).1
  · have h3 := (hb₀ κ (hs hκ) hκ.2).2
    have h4 := h.clock.pos κ (hs hκ)
    exact ⟨lt_of_lt_of_le (by positivity) (ge_of_tendsto h3 (h2 κ (hs hκ))), h3⟩

/-- **The first trial.** -/
theorem TileIn.portLim_first (h : TileIn l C I s c w r A E s₀ t₀ ω) (hE : TameOn l C E) (hw : ∀ a, 0 ≤ w a)
    (hg : ∀ κ x, Good (I κ x) (s κ x) c w) :
    PortLim l C (cfgF I s w false) (boxF I s w) E A (entRec I s w r false) (fun κ x i => (r κ x i).mass)
      (fun κ x i => decide (0 < (r κ x i).site.a)) ω :=
  h.portLim hw hg (h.trialX hw hg hE (h.trialW_first hw hg))

/-- **The retry** with the seed `d`. -/
theorem TileIn.portLim_retry (h : TileIn l C I s c w r A E s₀ t₀ ω) (hE : TameOn l C E) (hw : ∀ a, 0 ≤ w a)
    (hg : ∀ κ x, Good (I κ x) (s κ x) c w) (d : ℕ → ℕ) :
    PortLim l C (cfgF I s w true) (boxF I s w) E A (entRec I s w r true) (fun κ x i => (r κ x i).mass)
      (fun κ x i => decide (0 < (r κ x i).site.a)) fun κ x => auxOmega (cfgF I s w true κ x) (seqSeed (cfgF I s w true κ x) d) :=
  h.portLim hw hg (h.trialX hw hg hE (h.trialW_retry hw hg d))

end

end Anderson3D.PrefixCommit
