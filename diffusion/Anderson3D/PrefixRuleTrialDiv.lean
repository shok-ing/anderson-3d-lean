import Anderson3D.PrefixRuleTrialSt
import Anderson3D.PrefixZeroTrim
import Anderson3D.PrefixTreeAnalysis
import Anderson3D.GapALegalFormEnd

/-!
# The divisor tests and the running inverse of a stored trial

* `TrialX` : the hypotheses on one trial along the limit: `TrialW` (parameters, records, entering state), and the geometry of the box;
* `TrialX.tame_trialDiag`, `TrialX.tame_G0` : the entering operator and its inverse converge;
* `TrialX.stable_div` : **every divisor test is stable**. Nothing is assumed about the other tests;
* `TrialX.tame_run` : if there is no alarm and the divisor tests hold, the whole state converges at every step.
-/

namespace Anderson3D.PrefixRule

open Set Filter Topology Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixGreen
open Anderson3D.GapLoc Anderson3D.GapTrans Anderson3D.AugSweep
open AndersonTools

noncomputable section

/-! ## The divisor test as a comparison -/

section Div

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma vecNorm_eq (v : n → ℂ) : Traces.vecNorm v = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

/-- Invertible with a bounded inverse, as a lower bound of the smallest singular value. -/
theorem divOK_iff_sMin [Nonempty n] {M : Matrix n n ℂ} {K : ℝ} (hK : 0 < K) :
    (IsUnit M.det ∧ Traces.OpNormLe M⁻¹ K) ↔ K⁻¹ ≤ sMin M := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine le_sMin_iff.2 fun v => ?_
    have h4 := h3 (M *ᵥ v.ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h1, Matrix.one_mulVec, vecNorm_eq, vecNorm_eq] at h4
    rw [inv_mul_le_iff₀ hK]
    exact h4
  · intro h
    refine ⟨isUnit_of_sMin_pos ((inv_pos.2 hK).trans_le h), hK.le, fun v => ?_⟩
    have h1 := inv_le_of_le_sMin (inv_pos.2 hK) h (WithLp.toLp 2 v)
    rw [inv_inv] at h1
    rw [vecNorm_eq, vecNorm_eq]
    exact h1

/-- The number which the divisor test compares. -/
def divV (G : Matrix n n ℂ) (Z : Finset n) (d : n → ℂ) : ℝ := if Z.Nonempty then sMin (divZ G Z d) else 2

lemma opNormLe_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : m ≃ n) {M : Matrix n n ℂ} {K : ℝ} :
    Traces.OpNormLe (M.submatrix e e) K ↔ Traces.OpNormLe M K :=
  ⟨fun h => by simpa using GapALegalForm.opNormLe_submatrix e.symm.injective h, GapALegalForm.opNormLe_submatrix e.injective⟩

variable {P : ScaleParams} {H : HorizonConfig P} {s j : ℕ} {T : TileConfig P H s j}

/-- **The divisor test in a chart.** -/
theorem divOK_chart {f : n → Torus3D H.L} (hf : Function.Injective f) {st0 st : TileExecState P H T}
    (hZ : ∀ z ∈ st.editedSet, ∃ i, f i = z) {K : ℝ} (hK : 1 ≤ 2 * K) :
    DivOK T K st0 st ↔ K⁻¹ ≤ divV (st0.fullG.submatrix f f) (pull f st.editedSet) fun i => st.cumDiagShift (f i) := by
  have hK0 : 0 < K := by linarith
  have h1 := divZ_chart hf hZ st0.fullG st.cumDiagShift
  have h2 : DivOK T K st0 st ↔ IsUnit (divZ (st0.fullG.submatrix f f) (pull f st.editedSet) fun i => st.cumDiagShift (f i)).det ∧
      Traces.OpNormLe (divZ (st0.fullG.submatrix f f) (pull f st.editedSet) fun i => st.cumDiagShift (f i))⁻¹ K := by
    rw [h1, Matrix.det_submatrix_equiv_self, Matrix.inv_submatrix_equiv, opNormLe_reindex]
    rfl
  rw [h2]
  unfold divV
  by_cases h3 : (pull f st.editedSet).Nonempty
  · have : Nonempty {z // z ∈ pull f st.editedSet} := h3.to_subtype
    rw [ite_eq_left h3, divOK_iff_sMin hK0]
  · rw [ite_eq_right h3]
    have h4 : IsEmpty {z // z ∈ pull f st.editedSet} := ⟨fun z => h3 ⟨z.1, z.2⟩⟩
    refine ⟨fun _ => ?_, fun _ => ⟨by rw [Matrix.det_isEmpty]; exact isUnit_one, hK0.le, fun v => ?_⟩⟩
    · rw [inv_le_comm₀ hK0 two_pos]; linarith
    · unfold Traces.vecNorm Traces.vecNormSq
      simp

omit [DecidableEq n] in
lemma tame_divV [DecidableEq n] {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {G : ℝ → X → Matrix n n ℂ} {Z : ℝ → X → Finset n}
    {d : ℝ → X → n → ℂ} (hG : TameOn l C G) (hZ : StableOn l C Z) (hd : TameOn l C d) :
    TameOn l C fun κ x => divV (G κ x) (Z κ x) (d κ x) := by
  refine TameOn.bind hZ (G := fun Z κ x => divV (G κ x) Z (d κ x)) fun Z => TameOn.mono ?_ fun κ hκ => hκ.1
  unfold divV
  exact tame_cond _ ((hG.prodMk hd).map_continuous (g := fun p => sMin (divZ p.1 Z p.2)) (continuous_sMin.comp (continuous_divZ Z)))
    (.const 2)

end Div

/-! ## The trial along the limit -/

variable {W : Type*} [Fintype W] [DecidableEq W]
variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {s j : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)} {B : ∀ κ x, Finset (Torus3D (H κ x).L)}
  {E A : ℝ → X → ℝ} {rec : ∀ κ x, Torus3D (H κ x).L → SiteData} {mass : ∀ κ x, Torus3D (H κ x).L → ℝ}
  {sgn : ∀ κ x, Torus3D (H κ x).L → Bool} {ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)} {c : ∀ κ x, W ↪ Torus3D (H κ x).L}
  {p : ℝ → X → TrD W} {pR : ℝ → X → TrR} {t₀ : ℝ → ℝ}

/-- **One trial along the limit.** -/
structure TrialX (l : ℝ → Filter X) (C : Set ℝ) (T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x))
    (B : ∀ κ x, Finset (Torus3D (H κ x).L)) (E A : ℝ → X → ℝ) (rec : ∀ κ x, Torus3D (H κ x).L → SiteData)
    (mass : ∀ κ x, Torus3D (H κ x).L → ℝ) (sgn : ∀ κ x, Torus3D (H κ x).L → Bool)
    (ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)) (c : ∀ κ x, W ↪ Torus3D (H κ x).L) (p : ℝ → X → TrD W) (pR : ℝ → X → TrR)
    (t₀ : ℝ → ℝ) : Prop where
  base : TrialW l C T B E A rec mass sgn ω c p pR t₀
  L_top : ∀ κ ∈ C, Tendsto (fun x => (H κ x).L) (l κ) atTop
  adj : StableOn l C fun κ x (i k : W) => decide (ResetGeom.torusAdj (H κ x).L (c κ x i) (c κ x k))
  cov : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ z ∈ B κ x, ∀ w, ResetGeom.torusAdj (H κ x).L z w → ∃ k, c κ x k = w
  damp : ∀ κ ∈ C, ∃ c₀ > 0, Tendsto (fun x => (P κ x).q * (T κ x).t * ((P κ x).c_r / 2)) (l κ) (𝓝 c₀)
  E : TameOn l C E

omit [Fintype W] [DecidableEq W] in
lemma TrialX.mono (h : TrialX l C T B E A rec mass sgn ω c p pR t₀) (hC : C' ⊆ C) :
    TrialX l C' T B E A rec mass sgn ω c p pR t₀ :=
  ⟨h.base.mono hC, fun κ hκ => h.L_top κ (hC hκ), h.adj.mono hC, fun κ hκ => h.cov κ (hC hκ), fun κ hκ => h.damp κ (hC hκ), h.E.mono hC⟩

/-- State of the trial after `n` steps. -/
local notation "run" => fun n κ x => locRun (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) n (ω κ x)

variable [∀ κ, NeBot (l κ)]

/-- **The diagonal of the entering operator converges.** -/
theorem TrialW.tame_trialDiag (h : TrialW l C T B E A rec mass sgn ω c p pR t₀) (i : W) :
    TameOn l C fun κ x => trialDiag (T κ x) (B κ x) (rec κ x) (mass κ x) (sgn κ x) (c κ x i) := by
  obtain ⟨h1, h2, h3⟩ := h.sites 0
  refine (TameOn.bind (h2.map MD.kind) (G := fun k κ x => (rAt T B E rec mass sgn c p pR 0 κ x).diag (pR κ x) k i) fun k =>
    (h3.mono fun κ hκ => hκ.1).diag (h.pR.mono fun κ hκ => hκ.1) k i).congr fun κ hκ => ?_
  filter_upwards [h1 κ hκ, h.win κ hκ] with x h4 h5
  exact (h4.diag h5 i).symm

/-- **The entering inverse converges.** -/
theorem TrialX.tame_G0 (h : TrialX l C T B E A rec mass sgn ω c p pR t₀) :
    TameOn l C fun κ x => ((locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)).fullG.submatrix
      (c κ x) (c κ x) : Matrix W W ℂ) := by
  have hB : StableOn l C fun κ x (i : W) => decide (c κ x i ∈ B κ x) := StableOn.pi h.base.recs.inB
  refine tame_entryG h.base.entry h.damp (fun κ hκ => (h.base.box κ hκ).mono fun x hx => ⟨(c κ x).injective, fun z hz => ?_⟩)
    (PrefixZero.stableOn_trim_init (fun κ hκ => h.L_top κ hκ) hB (PrefixZero.stable_term_of_kind hB (StableOn.pi h.base.recs.kind))
      h.adj h.cov) h.adj h.base.tame_trialDiag h.E
  exact hx z ((Finset.filter_subset _ _) hz)

/-- The edited sites in the chart. -/
theorem TrialW.stable_ed (h : TrialW l C T B E A rec mass sgn ω c p pR t₀) (n : ℕ) :
    StableOn l C (fun κ x => pull (c κ x) ((run) n κ x).editedSet) ∧
      ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ z ∈ ((run) n κ x).editedSet, ∃ i, c κ x i = z := by
  obtain ⟨h1, h2, -⟩ := h.sites n
  refine ⟨(h2.map MD.ed).congr fun κ hκ => (h1 κ hκ).mono fun x hx => ?_, fun κ hκ => (h1 κ hκ).mono fun x hx z hz => ?_⟩
  · ext i
    unfold pull
    rw [Finset.mem_filter, hx.ed, Finset.mem_map' (c κ x)]
    simp
  · rw [hx.ed] at hz
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hz
    exact ⟨i, hi⟩

theorem TrialW.tame_cum (h : TrialW l C T B E A rec mass sgn ω c p pR t₀) (n : ℕ) :
    TameOn l C fun κ x (i : W) => ((run) n κ x).cumDiagShift (c κ x i) := by
  obtain ⟨h1, -, h3⟩ := h.sites n
  exact (TameOn.pi h3.cum).congr fun κ hκ => (h1 κ hκ).mono fun x hx => funext fun i => (hx.cum i).symm

omit [Fintype W] [DecidableEq W] [∀ κ, NeBot (l κ)] in
lemma TrialW.two_le (h : TrialW l C T B E A rec mass sgn ω c p pR t₀) {κ : ℝ} (hκ : κ ∈ C) : ∀ᶠ x in l κ, 2 ≤ (T κ x).t⁻¹ :=
  (h.entry κ hκ).mono fun x hx => by
    obtain ⟨η, C1, u0, ρ', N, K, st, m, σ, I1, I2⟩ := hx
    obtain ⟨δ, R, E', -, -⟩ := I1.core I2 (ω κ x)
    exact E'.D.hX

/-- The divisor test at the prefix `n`. -/
def DivT (T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)) (B : ∀ κ x, Finset (Torus3D (H κ x).L)) (E A : ℝ → X → ℝ)
    (rec : ∀ κ x, Torus3D (H κ x).L → SiteData) (mass : ∀ κ x, Torus3D (H κ x).L → ℝ) (sgn : ∀ κ x, Torus3D (H κ x).L → Bool)
    (ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)) (n : ℕ) (κ : ℝ) (x : X) : Prop :=
  DivOK (T κ x) (κ * (T κ x).t⁻¹ ^ 100) (locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x))
    (locRun (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) n (ω κ x))

/-- **Every divisor test is stable**, whatever the other tests say. -/
theorem TrialX.stable_div (h : TrialX l C T B E A rec mass sgn ω c p pR t₀) (hC : C ⊆ Ioi (1 / 2)) (n : ℕ) :
    ∃ d : ℝ → X → Bool, StableOn l C d ∧ ∀ κ ∈ C, ∀ᶠ x in l κ, (d κ x = true ↔ DivT T B E A rec mass sgn ω n κ x) := by
  obtain ⟨h1, h2⟩ := h.base.stable_ed n
  have h3 := tame_divV h.tame_G0 h1 (h.base.tame_cum n)
  have h4 : TameOn l C fun κ x => (T κ x).t ^ 100 :=
    (h.base.pR.t.map_continuous (continuous_pow 100)).congr fun κ hκ => (h.base.win κ hκ).mono fun x hx => by
      rw [← show (T κ x).t = (pR κ x).t from hx.t]
  refine ⟨_, stableOn_le h4 h3 fun κ hκ h0 => ?_, fun κ hκ => ?_⟩
  · obtain ⟨h5, h6⟩ := h.base.t κ hκ
    exact (pow_pos h5 100).ne' (tendsto_nhds_unique (h6.pow 100) h0.1)
  · filter_upwards [h2 κ hκ, h.base.two_le hκ] with x h5 h6
    have hk : 1 / 2 < κ := hC hκ
    have hX : (1 : ℝ) ≤ (T κ x).t⁻¹ ^ 100 := one_le_pow₀ (by linarith)
    have hK : 1 ≤ 2 * (κ * (T κ x).t⁻¹ ^ 100) := by nlinarith
    unfold DivT
    rw [divOK_chart (c κ x).injective h5 hK, decide_eq_true_eq, mul_inv, inv_pow, inv_inv, inv_mul_le_iff₀ (by linarith)]

/-! ## The state after `n` steps -/

/-- What has to hold for the state after `n` steps to converge. -/
def DivGood (T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)) (B : ∀ κ x, Finset (Torus3D (H κ x).L)) (E A : ℝ → X → ℝ)
    (rec : ∀ κ x, Torus3D (H κ x).L → SiteData) (mass : ∀ κ x, Torus3D (H κ x).L → ℝ) (sgn : ∀ κ x, Torus3D (H κ x).L → Bool)
    (ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)) (n : ℕ) (κ : ℝ) (x : X) : Prop :=
  n ≤ (T κ x).numSlots ∧ (locRun (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) n (ω κ x)).spatialAlarm = false ∧ ∀ i ≤ n, DivT T B E A rec mass sgn ω i κ x

omit [∀ κ, NeBot (l κ)] in
lemma divT_one {n : ℕ} {κ : ℝ} {x : X} (hk : κ ≤ 1) (h : DivT T B E A rec mass sgn ω n κ x) :
    DivOK (T κ x) ((T κ x).t⁻¹ ^ 100) (locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)) ((run) n κ x) :=
  ⟨h.1, Traces.opNormLe_mono h.2 (mul_le_of_le_one_left (pow_nonneg (inv_nonneg.2 (T κ x).t_pos.le) _) hk)⟩

/-- **The running inverse converges** while the divisor tests hold. -/
theorem TrialX.tame_G (h : TrialX l C T B E A rec mass sgn ω c p pR t₀) (hC : C ⊆ Iic 1) (n : ℕ)
    (hg : ∀ κ ∈ C, ∀ᶠ x in l κ, DivGood T B E A rec mass sgn ω n κ x) :
    TameOn l C fun κ x => (((run) n κ x).fullG.submatrix (c κ x) (c κ x) : Matrix W W ℂ) := by
  obtain ⟨h1, h2⟩ := h.base.stable_ed n
  refine (TameOn.bind h1 (G := fun Z κ x => wood ((locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)).fullG.submatrix
      (c κ x) (c κ x)) Z fun i => ((run) n κ x).cumDiagShift (c κ x i)) fun Z => ?_).congr fun κ hκ => ?_
  · refine tame_wood (h.tame_G0.mono fun κ hκ => hκ.1) ((h.base.tame_cum n).mono fun κ hκ => hκ.1) Z fun κ hκ => ?_
    obtain ⟨h5, h6⟩ := h.base.t κ hκ.1
    have h3 : ∀ᶠ x in l κ, (T κ x).t⁻¹ ^ 100 < (t₀ κ)⁻¹ ^ 100 + 1 :=
      ((h6.inv₀ h5.ne').pow 100).eventually_lt_const (lt_add_one _)
    refine ⟨(t₀ κ)⁻¹ ^ 100 + 1, ?_⟩
    filter_upwards [h3, h2 κ hκ.1, hg κ hκ.1, hκ.2] with x h7 h8 h9 h10
    obtain ⟨u, b⟩ := divT_one (hC hκ.1) (h9.2.2 n le_rfl)
    rw [← h10, divZ_chart (c κ x).injective h8]
    refine ⟨by rw [Matrix.det_submatrix_equiv_self]; exact u, fun a a' => ?_⟩
    rw [Matrix.inv_submatrix_equiv, Matrix.submatrix_apply]
    exact (HeatScores.norm_entry_le_of_opNormLe b _ _).trans h7.le
  · filter_upwards [h2 κ hκ, hg κ hκ, h.base.entry κ hκ] with x h5 h6 h7
    rw [fullG_div (ω κ x) h7 h6.1 h6.2.1 fun i hi => divT_one (hC hκ) (h6.2.2 i hi), wood_chart (c κ x).injective h5]

/-- **The whole state converges** after `n` steps, while the divisor tests hold. -/
theorem TrialX.tame_run (h : TrialX l C T B E A rec mass sgn ω c p pR t₀) (hC : C ⊆ Iic 1) (n : ℕ)
    (hg : ∀ κ ∈ C, ∀ᶠ x in l κ, DivGood T B E A rec mass sgn ω n κ x) : TameSite l C c ((run) n) := by
  obtain ⟨h1, h2, h3⟩ := h.base.sites n
  have hG := h.tame_G hC n hg
  have hk : ∀ i, StableOn l C fun κ x => (((run) n κ x).curSt.site (c κ x i)).kind := fun i =>
    (h2.map fun d => d.kind i).congr fun κ hκ => (h1 κ hκ).mono fun x hx => (hx.kind i).symm
  refine ⟨hk, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i k => ?_, ?_, ?_, ?_, fun κ hκ => ?_,
    fun κ hκ => ?_, fun κ hκ => ?_⟩
  · refine (h2.map fun d => decide (i ∈ d.rem)).congr fun κ hκ => (h1 κ hκ).mono fun x hx => decide_eq_decide.2 ?_
    rw [hx.rem, List.mem_map]
    exact ⟨fun h => ⟨i, h, rfl⟩, fun ⟨k, hk, h⟩ => (c κ x).injective h ▸ hk⟩
  · exact (h3.a i).congr fun κ hκ => (h1 κ hκ).mono fun x hx => (hx.a i).symm
  · exact (h3.ℓ i).congr fun κ hκ => (h1 κ hκ).mono fun x hx => (hx.ℓ i).symm
  · exact (h3.r i).congr fun κ hκ => (h1 κ hκ).mono fun x hx => (hx.r i).symm
  · exact (h3.m i).congr fun κ hκ => (h1 κ hκ).mono fun x hx => (hx.m i).symm
  · refine (TameOn.bind (hk i) (G := fun k κ x => if k = .terminal then (1 : ℂ) else (rAt T B E rec mass sgn c p pR n κ x).sA i) fun k =>
      tame_cond _ (.const 1) ((h3.sA i).mono fun κ hκ => hκ.1)).congr fun κ hκ => (h1 κ hκ).mono fun x hx => ?_
    dsimp only
    split_ifs with h5
    · rfl
    · exact (hx.sA i (by rw [← hx.kind i]; exact h5)).symm
  · exact hG.map_continuous (g := fun M : Matrix W W ℂ => M i k) (continuous_id.matrix_elem i k)
  · exact h.base.pR.t.congr fun κ hκ => (h.base.win κ hκ).mono fun x hx => hx.t.symm
  · exact h.base.pR.w.congr fun κ hκ => (h.base.win κ hκ).mono fun x hx => hx.w.symm
  · exact h.base.pR.q.congr fun κ hκ => (h.base.win κ hκ).mono fun x hx => hx.q.symm
  · exact (h1 κ hκ).mono fun x hx => hx.off
  · obtain ⟨a, ha, h4⟩ := h.base.low 4 hκ
    obtain ⟨b, hb, h5⟩ := h.base.low 1 hκ
    refine ⟨min a b, lt_min ha hb, ?_⟩
    filter_upwards [h4, h5, h.base.entry κ hκ, hg κ hκ] with x h6 h7 h8 h9 i hi
    obtain ⟨g1, g2⟩ := act_low (ω κ x) h8 h9.1 h9.2.1 hi
    rw [pow_one] at h7
    exact ⟨(min_le_left _ _).trans (h6.trans g1), fun hc => (min_le_right _ _).trans (h7.trans (g2 hc))⟩
  · filter_upwards [h.base.entry κ hκ, hg κ hκ] with x h8 h9 i hi
    exact (P κ x).hq0.trans_le (mass_low (ω κ x) h8 h9.1 h9.2.1 hi).2

end

end Anderson3D.PrefixRule
