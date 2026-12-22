import Anderson3D.VarStepTiesSeq
import Anderson3D.VarStepSweep
import Anderson3D.PrefixCouplingLim
import Anderson3D.PrefixCommitSweep
import Mathlib.Data.Finsupp.Encodable

/-!
# The family of horizons for the limit of the stored run

* `Mem` : one horizon of the finished run with its constants, i.e. one member of a sequence `HorSeq`; `Mem.d` are its data.
* `Approach l C qs` : the filters `l κ` lead to the limit `q → qs`, `m → ∞`, `L → ∞`, with the factor `κ`; the sizes of the rules have
  no ties at `qs` (`SizesOK`). Everything is stated for all such filters. **Rounding of the sizes, once for all stages**: `Approach.size`,
  `Approach.late`, `Approach.stageShape`.
* `Pat` : a finite pattern of signs, flips and seeds, at positions; there are countably many. `SampleOn l C ω ξ` : in the chart with root
  `0`, at every position with coordinates `≥ 0`, the samples `ω κ x` are eventually those of the pattern `ξ`. `exists_sample` : there are
  such samples for every pattern.
-/

namespace Anderson3D.PrefixStage

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.GapA.Sched Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.Multiscale Anderson3D.VarStep
open Anderson3D.PrefixTree Anderson3D.PrefixCommit Anderson3D.PrefixLim
open AndersonTools

noncomputable section

variable {a b : ℝ}

/-- **One horizon of the finished run**, with its constants. -/
structure Mem (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (D N : ℕ) (β σ t₁ : ℝ) : Type where
  c : Consts4 ha hab hb
  R : Rows c.k
  z : Hz c.k
  depth : c.D = D
  unif : Unif c R N
  extra : FullRows c N
  q_lt : c.k.q < β
  sigma : z.σ = σ
  clock_le : z.H.clock 0 ≤ t₁
  clock_le_inv : z.H.clock 0 ≤ (N : ℝ)⁻¹
  L_ge : (z.H.clock z.H.m) ^ (-20 : ℝ) ≤ (z.H.L : ℝ)
  L_le : (z.H.L : ℝ) ≤ 4 * (z.H.clock z.H.m) ^ (-20 : ℝ)

variable {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {D N : ℕ} {β σ t₁ : ℝ}

/-- The data of the stored run. -/
abbrev Mem.d (x : Mem ha hab hb D N β σ t₁) : RuleData ha hab hb := dataOf x.c.D x.z

/-- The step. -/
abbrev Mem.q (x : Mem ha hab hb D N β σ t₁) : ℝ := x.c.k.q

/-- The members of a sequence. -/
def mem {qs : ℝ} {kf : Factor} {M : Set ℝ} (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M) (n : ℕ) :
    Mem ha hab hb D N β σ t₁ :=
  ⟨S.c n, S.R n, S.z n, S.depth n, S.unif n, S.extra n, S.q_lt n, S.sigma n, S.clock_le n, S.clock_le_inv n, S.L_ge n, S.L_le n⟩

namespace Mem

variable (x : Mem ha hab hb D N β σ t₁)

lemma hq : x.q ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [x.c.k.hq_lo], x.c.k.hq_lt1⟩

lemma clock_eq (j : ℕ) : x.d.H.clock j = Replay.clockM σ x.q x.d.H.m j := by
  have h : ∀ s : ℝ, x.z.σ = s → x.z.H.clock j = Replay.clockM s x.c.k.q x.z.H.m j := by rintro s rfl; rfl
  exact h σ x.sigma

lemma lam_eq : x.d.H.lam = Real.sqrt (Replay.lambdaSq σ x.q x.d.H.m) := by
  have h : ∀ s : ℝ, x.z.σ = s → x.z.H.lam = Real.sqrt (Replay.lambdaSq s x.c.k.q x.z.H.m) := by rintro s rfl; rfl
  exact h σ x.sigma

include x in
lemma sigma_pos : 0 < σ := x.sigma ▸ x.z.hσ0

lemma clock0_small : x.d.H.clock 0 ≤ schedTstar Freedman.BPar := (x.c.dagClock x.z).trans (min_le_left _ _)

lemma clock_small (j : ℕ) : x.d.H.clock j ≤ schedTstar Freedman.BPar := by
  refine le_trans ?_ x.clock0_small
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    refine le_trans ?_ ih
    rw [x.d.H.clock_succ]
    exact mul_le_of_le_one_left (x.d.H.clock_pos j).le x.hq.2.le

include x in
lemma sigma_lt : σ < 1 := by
  have h0 := x.clock_le_inv
  have h1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.2 x.unif.N_pos)
  have h2 := x.clock_eq 0
  have hσ := x.sigma_pos
  have h3 : 0 < x.q ^ x.d.H.m := pow_pos x.hq.1 _
  have h4 : x.q ^ x.d.H.m < 1 := pow_lt_one₀ x.hq.1.le x.hq.2 x.d.H.hm_pos.ne'
  have h5 : Replay.clockM σ x.q x.d.H.m 0 = σ ^ 2 / (1 - x.q ^ x.d.H.m) := by
    unfold Replay.clockM Replay.lambdaSq; rw [pow_zero, mul_one]
  have h6 : σ ^ 2 / (1 - x.q ^ x.d.H.m) ≤ 1 := by rw [← h5, ← h2]; exact h0.trans h1
  rw [div_le_one (by linarith)] at h6
  nlinarith

end Mem

/-! ## 1. Rounding of the sizes -/

/-- At `qs` no size of the rules is tied in the limit, at any stage. -/
def SizesOK (a b σ : ℝ) (D : ℕ) (qs : ℝ) : Prop :=
  ∀ {X : Type} {l : Filter X} {q : X → ℝ} {m : X → ℕ}, Tendsto q l (𝓝 qs) → Tendsto m l atTop → ∀ j : ℕ,
    (∀ r ∈ runSizes a b σ D, ∃ c d : ℤ, ∀ᶠ x in l, let y := r.eval (q x) (Replay.clockM σ (q x) (m x) j)
      ⌈y⌉ = c ∧ ⌊y⌋ = d ∧
        ∀ n : ℤ, ((n : ℝ) ≤ y ↔ n ≤ d) ∧ (y ≤ n ↔ c ≤ n) ∧ ((n : ℝ) < y ↔ n < c) ∧ (y < n ↔ d < n)) ∧
    ∃ p : Prop, ∀ᶠ x in l, (Replay.clockM σ (q x) (m x) j ^ Freedman.aPar < Real.sqrt (Replay.lambdaSq σ (q x) (m x)) ↔ p)

/-- **The excluded steps** are countably many. -/
theorem exists_sizesOK (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {D : ℕ} (hD : 0 < D) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ Ec : Set ℝ, Ec.Countable ∧ ∀ qs ∈ Ioo (0 : ℝ) 1, qs ∉ Ec → SizesOK a b σ D qs := by
  obtain ⟨E, hE, h⟩ := exists_avoid_q (r := fun i => (runSizes a b σ D).get i)
    (fun i => runSizes_pos ha hab hb σ hD _ (List.get_mem _ i)) hσ0 hσ1 Freedman.aPar_pos (by unfold Freedman.aPar; norm_num)
  refine ⟨E, hE, fun qs hqs hn X l q m hq hm j => ?_⟩
  obtain ⟨h1, h2⟩ := h qs hqs hn hq hm j
  refine ⟨fun r hr => ?_, h2⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hr
  exact h1 i

/-- **The approach to the limit.** `C` are factors, `l κ` leads to the limit point `qs` with the factor `κ`. -/
structure Approach (l : ℝ → Filter (Mem ha hab hb D N β σ t₁)) (C : Set ℝ) (qs : ℝ) : Prop where
  sub : C ⊆ Ioo (15 / 16) 1
  kap : ∀ κ ∈ C, ∀ᶠ x in l κ, x.d.H.κ.val = κ
  q : ∀ κ ∈ C, Tendsto (fun x => x.q) (l κ) (𝓝 qs)
  m : ∀ κ ∈ C, Tendsto (fun x => x.d.H.m) (l κ) atTop
  L : ∀ κ ∈ C, Tendsto (fun x => x.d.H.L) (l κ) atTop
  qs_lo : 3 / 4 < qs
  qs_lt : qs < β
  β_lt : β < 1
  σ_pos : 0 < σ
  σ_lt : σ < 1
  sizes : SizesOK a b σ D qs

namespace Approach

variable {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} {qs : ℝ} (h : Approach l C qs)
include h

lemma qs_mem : qs ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h.qs_lo], h.qs_lt.trans h.β_lt⟩

lemma clock {κ : ℝ} (hκ : κ ∈ C) (j : ℕ) : Tendsto (fun x => x.d.H.clock j) (l κ) (𝓝 (σ ^ 2 * qs ^ j)) := by
  simp only [Mem.clock_eq]
  exact (clock_tendsto σ h.qs_mem (h.q κ hκ) (h.m κ hκ)).2 j

lemma clock_lim_pos (j : ℕ) : 0 < σ ^ 2 * qs ^ j := mul_pos (pow_pos h.σ_pos 2) (pow_pos h.qs_mem.1 j)

/-- The union of the filters. -/
lemma sup_q : Tendsto (fun x => x.q) (⨆ κ ∈ C, l κ) (𝓝 qs) := tendsto_iSup.2 fun κ => tendsto_iSup.2 (h.q κ)

lemma sup_m : Tendsto (fun x => x.d.H.m) (⨆ κ ∈ C, l κ) atTop := tendsto_iSup.2 fun κ => tendsto_iSup.2 (h.m κ)

/-- **Rounded sizes at every stage, the same for all factors.** -/
theorem size (j : ℕ) {r : Size} (hr : r ∈ runSizes a b σ D) : ∃ c d : ℕ, ∀ κ ∈ C, ∀ᶠ x in l κ,
    ⌈r.eval x.q (x.d.H.clock j)⌉₊ = c ∧ ⌊r.eval x.q (x.d.H.clock j)⌋₊ = d := by
  obtain ⟨c, d, h1⟩ := (h.sizes h.sup_q h.sup_m j).1 r hr
  refine ⟨c.toNat, d.toNat, fun κ hκ => ?_⟩
  have h2 := eventually_iSup.1 (eventually_iSup.1 h1 κ) hκ
  filter_upwards [h2] with x hx
  rw [x.clock_eq]
  exact ⟨by rw [← hx.1]; exact (Int.ceil_toNat _).symm, by rw [← hx.2.1]; exact (Int.floor_toNat _).symm⟩

/-- **Comparisons of the sizes with integers, at every stage**, decided the same way for all factors. -/
theorem size_cmp (j : ℕ) {r : Size} (hr : r ∈ runSizes a b σ D) (n : ℤ) : ∃ p₁ p₂ p₃ p₄ : Bool, ∀ κ ∈ C, ∀ᶠ x in l κ,
    decide ((n : ℝ) ≤ r.eval x.q (x.d.H.clock j)) = p₁ ∧ decide (r.eval x.q (x.d.H.clock j) ≤ n) = p₂ ∧
      decide ((n : ℝ) < r.eval x.q (x.d.H.clock j)) = p₃ ∧ decide (r.eval x.q (x.d.H.clock j) < n) = p₄ := by
  obtain ⟨c, d, h1⟩ := (h.sizes h.sup_q h.sup_m j).1 r hr
  refine ⟨decide (n ≤ d), decide (c ≤ n), decide (n < c), decide (d < n), fun κ hκ => ?_⟩
  have h2 := eventually_iSup.1 (eventually_iSup.1 h1 κ) hκ
  filter_upwards [h2] with x hx
  rw [x.clock_eq]
  obtain ⟨g1, g2, g3, g4⟩ := hx.2.2 n
  exact ⟨decide_eq_decide.2 g1, decide_eq_decide.2 g2, decide_eq_decide.2 g3, decide_eq_decide.2 g4⟩

/-- **The late flag at every stage.** -/
theorem late (j : ℕ) : ∃ p : Bool, ∀ κ ∈ C, ∀ᶠ x in l κ, decide (x.d.H.lam > x.d.H.clock j ^ Freedman.aPar) = p := by
  obtain ⟨p, h1⟩ := (h.sizes h.sup_q h.sup_m j).2
  classical
  refine ⟨decide p, fun κ hκ => ?_⟩
  have h2 := eventually_iSup.1 (eventually_iSup.1 h1 κ) hκ
  filter_upwards [h2] with x hx
  rw [x.clock_eq, x.lam_eq]
  exact decide_eq_decide.2 hx

/-- **The side of the tiles.** -/
theorem side_ev (j : ℕ) : ∃ c : ℕ, 1 ≤ c ∧ ∀ κ ∈ C, ∀ᶠ x in l κ, side x.d.H j = c := by
  obtain ⟨c, _, h1⟩ := h.size j (r := .pow 1 6 0) (by simp [runSizes])
  refine ⟨max c 1, le_max_right _ _, fun κ hκ => (h1 κ hκ).mono fun x hx => ?_⟩
  have h2 : side x.d.H j = c := by rw [side_eq x.d.H x.q]; exact hx.1
  have h3 : 0 < side x.d.H j := Nat.ceil_pos.2 (Real.rpow_pos_of_pos (x.d.H.clock_pos j) _)
  omega

end Approach

/-- The stage `s`, for all members; the value matters for `s < m` only. -/
def stg (s : ℕ) (x : Mem ha hab hb D N β σ t₁) : Fin x.d.H.m := ⟨min s (x.d.H.m - 1), by have := x.d.H.hm_pos; omega⟩

lemma stg_val {s : ℕ} {x : Mem ha hab hb D N β σ t₁} (h : s < x.d.H.m) : stg s x = ⟨s, h⟩ := Fin.ext (by simp only [stg]; omega)

namespace Approach

variable {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} {qs : ℝ} (h : Approach l C qs)
include h

lemma stg_ev (s : ℕ) {κ : ℝ} (hκ : κ ∈ C) : ∀ᶠ x in l κ, (stg s x).val = s :=
  ((h.m κ hκ).eventually_gt_atTop s).mono fun x hx => by rw [stg_val hx]

/-- **The shape of every stage**, the same for all factors. -/
theorem stageShape (s : ℕ) : ∃ c : ShapeConst, StageShape l C (fun _ x => x.d.I) (fun _ x => stg s x) c := by
  obtain ⟨b₀, hb₀, h1⟩ := h.side_ev s
  obtain ⟨R0, _, h2⟩ := h.size s (r := .pow 1 Freedman.uPar 0) (by simp [runSizes])
  obtain ⟨β₀, _, h3⟩ := h.size s (r := .pow 1 5 0) (by simp [runSizes])
  obtain ⟨Ra, _, h4⟩ := h.size s (r := .pow 10 Freedman.chiPar 0) (by simp [runSizes])
  obtain ⟨p, h5⟩ := h.late s
  refine ⟨⟨b₀, R0, β₀, Freedman.BPar, Ra, p⟩, hb₀, h.L, fun κ hκ => ?_, fun κ hκ => ?_, fun κ hκ => ?_,
    fun κ _ => .of_forall fun x => rfl, fun κ hκ => ?_, fun κ hκ => ?_, fun κ _ => .of_forall fun x => x.clock_small _⟩
  · filter_upwards [h1 κ hκ, h.stg_ev s hκ] with x e1 e2; rw [e2]; exact e1
  · filter_upwards [h2 κ hκ, h.stg_ev s hκ] with x e1 e2; rw [e2]; simpa [Size.eval] using e1.1
  · filter_upwards [h3 κ hκ, h.stg_ev s hκ] with x e1 e2; rw [e2, buf5_eq x.d.H x.q]; exact e1.1
  · filter_upwards [h4 κ hκ, h.stg_ev s hκ] with x e1 e2; rw [e2]; simpa [Size.eval] using e1.1
  · filter_upwards [h5 κ hκ, h.stg_ev s hκ] with x e1 e2; rw [e2]; exact e1

/-- **The clearing cutoff passes every stage.** -/
theorem clear_ev (s : ℕ) {κ : ℝ} (hκ : κ ∈ C) : ∀ᶠ x in l κ, s < x.d.H.J_clear := by
  have hs := h.clock hκ s
  have h0 := h.clock_lim_pos s
  have hlog : Tendsto (fun x : Mem ha hab hb D N β σ t₁ => |Real.log x.q|) (l κ) (𝓝 |Real.log qs|) :=
    ((h.q κ hκ).log h.qs_mem.1.ne').abs
  have h1 : Tendsto (fun x : Mem ha hab hb D N β σ t₁ => Replay.logClock (x.d.H.clock s)) (l κ)
      (𝓝 (Real.log (1 / (σ ^ 2 * qs ^ s)))) := (tendsto_const_nhds.div hs h0.ne').log (by positivity)
  -- the last clock tends to zero
  have h2 : Tendsto (fun x : Mem ha hab hb D N β σ t₁ => x.d.H.clock x.d.H.m) (l κ) (𝓝 0) := by
    have h3 := (clock_tendsto σ h.qs_mem (h.q κ hκ) (h.m κ hκ)).1
    have h4 := h3.mul (h.clock hκ 0)
    rw [zero_mul] at h4
    refine h4.congr fun x => ?_
    rw [x.clock_eq, x.clock_eq]
    unfold Replay.clockM
    ring
  have h5 : Tendsto (fun x : Mem ha hab hb D N β σ t₁ => Replay.logClock (x.d.H.clock x.d.H.m)) (l κ) atTop := by
    have h6 : Tendsto (fun x : Mem ha hab hb D N β σ t₁ => (x.d.H.clock x.d.H.m)⁻¹) (l κ) atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨h2, .of_forall fun x => x.d.H.clock_pos _⟩)
    refine (Real.tendsto_log_atTop.comp h6).congr fun x => ?_
    simp only [Function.comp_apply, Replay.logClock, one_div]
  obtain ⟨A, hA⟩ : ∃ A, A = Real.log (1 / (σ ^ 2 * qs ^ s)) + 1 := ⟨_, rfl⟩
  filter_upwards [h1.eventually_lt_const (show _ < A by rw [hA]; linarith), hlog.eventually_lt_const (lt_add_one _),
    h5.eventually_ge_atTop (2 * (A + (|Real.log qs| + 1)))] with x g1 g2 g3
  by_contra hcon
  have g5 : Replay.logClock (x.d.H.clock x.d.H.J_clear) ≤ Replay.logClock (x.d.H.clock s) := by
    have g6 : ∀ i j : ℕ, i ≤ j → x.d.H.clock j ≤ x.d.H.clock i := fun i j hij => by
      induction hij with
      | refl => exact le_rfl
      | step _ ih =>
        refine le_trans ?_ ih
        rw [x.d.H.clock_succ]
        exact mul_le_of_le_one_left (x.d.H.clock_pos _).le x.hq.2.le
    have g7 := g6 _ _ (not_lt.1 hcon)
    unfold Replay.logClock
    exact Real.log_le_log (one_div_pos.2 (x.d.H.clock_pos _)) (one_div_le_one_div_of_le (x.d.H.clock_pos _) g7)
  have g9 : Replay.logClock (x.d.H.clock x.d.H.m) / 2 - |Real.log x.q| ≤ Replay.logClock (x.d.H.clock x.d.H.J_clear) :=
    x.d.H.hJ_z_ge
  linarith

end Approach

/-! ## 2. Samples -/

/-- **A finite pattern**: positive signs, flips, seeds. -/
abbrev Pat : Type := Finset (Fin 3 → ℤ) × Finset ((Fin 3 → ℤ) × ℕ) × ((ℕ × (Fin 3 → ℤ) × ℕ) →₀ ℕ)

example : Countable Pat := inferInstance

/-- **The samples show the pattern `ξ`** at all positions with coordinates `≥ 0`. The seeds are attached to the corners of the tiles. -/
structure SampleOn (l : ℝ → Filter (Mem ha hab hb D N β σ t₁)) (C : Set ℝ) (ω : ∀ (_ : ℝ) (x : Mem ha hab hb D N β σ t₁), x.d.Om)
    (ξ : Pat) : Prop where
  sign : ∀ z : Fin 3 → ℤ, (∀ i, 0 ≤ z i) → ∀ κ ∈ C, ∀ᶠ x in l κ, ω κ x (.inl (coordChart 0 0 z)) = decide (z ∈ ξ.1)
  flip : ∀ z : Fin 3 → ℤ, (∀ i, 0 ≤ z i) → ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ n : Fin (x.d.H.m - 1),
    ω κ x (.inr (.inl (coordChart 0 0 z, n))) = decide ((z, n.val) ∈ ξ.2.1)
  seed : ∀ w : Fin 3 → ℤ, (∀ i, 0 ≤ w i) → ∀ s : ℕ, ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ hs : s < x.d.H.m, IsCorner (side x.d.H s) 0 w →
    ∀ j : Fin (x.d.I.cfg ⟨s, hs⟩ ((x.d.I.grid ⟨s, hs⟩).tileOf (coordChart 0 0 w)) false).numSlots,
      (ω κ x (.inr (.inr ⟨⟨s, hs⟩, (x.d.I.grid ⟨s, hs⟩).tileOf (coordChart 0 0 w), j⟩))).val =
        min (ξ.2.2 (s, w, j.val)) (2 * (side x.d.H s ^ 3 - j.val) - 1)

/-- Position of a site. -/
def posOf {L : ℕ} (y : Torus3D L) : Fin 3 → ℤ := fun i => ((y i).val : ℤ)

lemma posOf_chart {L : ℕ} [NeZero L] {z : Fin 3 → ℤ} (h : ∀ i, 0 ≤ z i ∧ z i < L) : posOf (coordChart (0 : Torus3D L) 0 z) = z := by
  funext i
  have h1 := val_coord (o := (0 : ZMod L)) (h i).1 (h i).2
  unfold posOf coordChart
  simp only [Pi.zero_apply, zero_add, add_zero, sub_zero] at h1 ⊢
  rw [h1]; exact Int.toNat_of_nonneg (h i).1

open Classical in
/-- Position of the corner of a tile. -/
def cornerPos {L : ℕ} [NeZero L] (G : Grid L) (k : Fin G.nT) : Fin 3 → ℤ :=
  if h : ∃ w : Fin 3 → ℤ, (∀ i, RegAx L G.b (w i + (0 : Fin 3 → ℤ) i)) ∧ IsCorner G.b 0 w ∧ G.tileOf (coordChart G.o 0 w) = k
  then h.choose else 0

lemma cornerPos_eq {L : ℕ} [NeZero L] {G : Grid L} {w : Fin 3 → ℤ} (h : ∀ i, RegAx L G.b (w i + (0 : Fin 3 → ℤ) i))
    (hc : IsCorner G.b 0 w) : cornerPos G (G.tileOf (coordChart G.o 0 w)) = w := by
  have hex : ∃ w' : Fin 3 → ℤ, (∀ i, RegAx L G.b (w' i + (0 : Fin 3 → ℤ) i)) ∧ IsCorner G.b 0 w' ∧
      G.tileOf (coordChart G.o 0 w') = G.tileOf (coordChart G.o 0 w) := ⟨w, h, hc, rfl⟩
  unfold cornerPos
  rw [dite_eq_left hex]
  exact corner_unique h hex.choose_spec.1 hc hex.choose_spec.2.1 hex.choose_spec.2.2

/-- The sample of a pattern. -/
def smp (ξ : Pat) (x : Mem ha hab hb D N β σ t₁) : x.d.Om
  | .inl y => decide (posOf y ∈ ξ.1)
  | .inr (.inl (y, n)) => decide ((posOf y, n.val) ∈ ξ.2.1)
  | .inr (.inr c) => ⟨min (ξ.2.2 (c.1.val, cornerPos (x.d.I.grid c.1) c.2.1, c.2.2.val))
      (2 * ((x.d.I.cfg c.1 c.2.1 false).numSlots - c.2.2.val) - 1), by have := letters_pos c.2.2; omega⟩

/-- **Every pattern has samples.** -/
theorem sampleOn_smp {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} {qs : ℝ} (h : Approach l C qs) (ξ : Pat) :
    SampleOn l C (fun _ x => smp ξ x) ξ := by
  have hbig : ∀ z : Fin 3 → ℤ, ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ i, z i < x.d.H.L := fun z κ hκ => by
    have h1 := (tendsto_natCast_atTop_atTop (R := ℤ)).comp (h.L κ hκ)
    exact eventually_all.2 fun i => h1.eventually_gt_atTop (z i)
  refine ⟨fun z hz κ hκ => ?_, fun z hz κ hκ => ?_, fun w hw s κ hκ => ?_⟩
  · filter_upwards [hbig z κ hκ] with x hx
    change decide (posOf _ ∈ ξ.1) = _
    rw [posOf_chart fun i => ⟨hz i, hx i⟩]
  · filter_upwards [hbig z κ hκ] with x hx n
    change decide ((posOf _, n.val) ∈ ξ.2.1) = _
    rw [posOf_chart fun i => ⟨hz i, hx i⟩]
  · obtain ⟨b₀, hb₀, h1⟩ := h.side_ev s
    filter_upwards [h1 κ hκ, hbig (fun i => w i + 9 * b₀) κ hκ] with x e1 e2 hs hc j
    have hreg : ∀ i, RegAx x.d.H.L (side x.d.H s) (w i + (0 : Fin 3 → ℤ) i) := fun i => by
      rw [e1, Pi.zero_apply, add_zero]
      exact regAx_of_lt hb₀ (hw i) (e2 i).le
    have hp : cornerPos (x.d.I.grid ⟨s, hs⟩) ((x.d.I.grid ⟨s, hs⟩).tileOf (coordChart 0 0 w)) = w :=
      cornerPos_eq (G := x.d.I.grid ⟨s, hs⟩) hreg hc
    have hn := numSlots_regular x.d.I ⟨s, hs⟩ (by change 0 < side x.d.H s; omega) hreg hc
    change min (ξ.2.2 (s, cornerPos (x.d.I.grid ⟨s, hs⟩) ((x.d.I.grid ⟨s, hs⟩).tileOf (coordChart 0 0 w)), j.val))
      (2 * ((x.d.I.cfg ⟨s, hs⟩ ((x.d.I.grid ⟨s, hs⟩).tileOf (coordChart 0 0 w)) false).numSlots - j.val) - 1) = _
    rw [hp]
    exact congrArg (fun k => min (ξ.2.2 (s, w, j.val)) (2 * (k - j.val) - 1)) hn

end

end Anderson3D.PrefixStage
