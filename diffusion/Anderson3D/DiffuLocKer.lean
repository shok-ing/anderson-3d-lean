import Anderson3D.DiffuRows

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: local kernels

`LocKer N`: a random kernel whose entries at fixed displacements are local fields and whose rows have uniformly small
tails. It maps local fields to local fields (`LocKer.loc`) and commutes with slow plane waves up to `o(1)`
(`LocKer.phase`). `tail_g`: tails of the Green matrix at a fixed stage. `locKer_B`, `locKer_Bt`: the measurement
kernel of a fixed stage, one shape at a time, and its transpose.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

/-- `y` is one of the points `x + w`, `w ∈ F`. -/
def Near (L : ℕ) (F : Finset Site3D) (x y : Torus3D L) : Prop := ∃ w ∈ F, y = x + projTorus L w

lemma Near.mono {L : ℕ} {F G : Finset Site3D} (h : F ⊆ G) {x y : Torus3D L} (hn : Near L F x y) : Near L G x y := by
  obtain ⟨w, hw, e⟩ := hn; exact ⟨w, h hw, e⟩

lemma canon_ev (w : Site3D) {l : Filter ℕ} {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto (fun n => (L n : ℝ)) l atTop) : ∀ᶠ n in l, Canon (L n) w := by
  filter_upwards [hL.eventually_ge_atTop (2 * (linfDist3D w 0 : ℝ) + 1)] with n hn
  refine torusRep_projTorus ?_
  have : 2 * linfDist3D w 0 + 1 ≤ L n := by exact_mod_cast hn
  omega

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ : ℕ → ℝ}

open Classical in
/-- Local kernels. -/
structure LocKer (R : RunData σ u v) (N : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → Torus3D (R.L n) → ℂ) : Prop where
  tail : ∀ ε > 0, ∃ F : Finset Site3D, ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x, ∑ y, (if Near (R.L n) F x y then 0 else ‖N n z.1 z.2 x y‖) ≤ ε
  loc : ∀ w : Site3D, R.Loc fun n ω E x => N n ω E x (x + projTorus (R.L n) w)
  sup : ∃ K, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x, ∑ y, ‖N n z.1 z.2 x y‖ ≤ K

lemma L_lim (hB : R.Basic) : Tendsto (fun n => (R.L n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ hB.L_big
  filter_upwards [hB.T_lim.eventually (gt_mem_nhds one_pos)] with n hn
  have := pow_le_one₀ (n := 4) (hB.t_pos n _).le hn.le
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) this

/-- Sum over the near points. -/
lemma sum_near {n : ℕ} {F : Finset Site3D} (hF : ∀ w ∈ F, Canon (R.L n) w) (x : Torus3D (R.L n)) (f : Torus3D (R.L n) → ℂ) [DecidablePred (Near (R.L n) F x)] :
    ∑ y, (if Near (R.L n) F x y then f y else 0) = ∑ w ∈ F, f (x + projTorus (R.L n) w) := by
  classical
  rw [← Finset.sum_filter]
  refine (Finset.sum_nbij (fun w => x + projTorus (R.L n) w) ?_ ?_ ?_ fun w _ => rfl).symm
  · intro w hw; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hw, rfl⟩
  · intro w hw w' hw' h
    have h1 : projTorus (R.L n) w = projTorus (R.L n) w' := add_left_cancel h
    rw [← show torusRep _ (projTorus _ w) = w from hF w hw, h1]; exact hF w' hw'
  · intro y hy
    obtain ⟨-, w, hw, e⟩ := Finset.mem_filter.1 hy
    exact ⟨w, hw, e.symm⟩

namespace LocKer

variable {N : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → Torus3D (R.L n) → ℂ}

/-- A local kernel maps local fields to local fields. -/
theorem app (h : R.LocKer N) (hP : R.Prefix δ) (hB : R.Basic) {β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (hβ : R.Loc β) :
    R.Loc fun n ω E x => ∑ y, N n ω E x y * β n ω E y := by
  classical
  obtain ⟨K, hK, h1⟩ := h.sup
  obtain ⟨B, hB0, h2, -⟩ := id hβ
  refine Loc.of_unif hB (mul_nonneg hK hB0) ?_ fun ε hε => ?_
  · filter_upwards [h1, h2] with n h1 h2 z hz x
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => ?_).trans ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (h1 z hz x) hB0)))
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h2 z hz y) (norm_nonneg _)
  · obtain ⟨F, hF⟩ := h.tail (ε / (B + 1)) (by positivity)
    refine ⟨fun n ω E x => ∑ w ∈ F, N n ω E x (x + projTorus (R.L n) w) * β n ω E (x + projTorus (R.L n) w),
      Loc.sum hB F fun w _ => (h.loc w).mul (hβ.shift hP w), ?_⟩
    have hc : ∀ᶠ n in atTop, ∀ w ∈ F, Canon (R.L n) w := (Filter.eventually_all_finset F).2 fun w _ => canon_ev w (L_lim hB)
    filter_upwards [hF, h2, hc] with n hF h2 hc z hz x
    rw [← sum_near hc x fun y => N n z.1 z.2 x y * β n z.1 z.2 y, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun y => (if Near (R.L n) F x y then 0 else ‖N n z.1 z.2 x y‖) * B) fun y _ => ?_).trans
      ((Finset.sum_mul _ _ _).symm.le.trans ((mul_le_mul_of_nonneg_right (hF z hz x) hB0).trans ?_)))
    · split_ifs
      · simp
      · rw [sub_zero, norm_mul]; exact mul_le_mul_of_nonneg_left (h2 z hz y) (norm_nonneg _)
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

variable {k : Fin 3 → ℝ} {ψ : ∀ n, Torus3D (R.L n) → ℂ} {ep : ℕ → Site3D → ℂ}

lemma ep_lim (hB : R.Basic) (hψ : R.PhaseT k ψ ep) (w : Site3D) : Tendsto (fun n => ‖ep n w - 1‖) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ((√(R.T n) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hB.T_lim
    rw [Real.sqrt_zero] at this
    exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp this
  have h2 := h1.mul (hψ.lim w)
  rw [zero_mul] at h2
  refine tendsto_zero_iff_norm_tendsto_zero.1 (h2.congr fun n => ?_)
  have : ((√(R.T n) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (hB.t_pos n _)).ne'
  push_cast; field_simp

/-- A local kernel commutes with slow plane waves. -/
theorem phase (h : R.LocKer N) (hB : R.Basic) (hψ : R.PhaseT k ψ ep) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x, ∑ y, ‖N n z.1 z.2 x y‖ * ‖ψ n y - ψ n x‖ ≤ ε := by
  classical
  obtain ⟨K, hK, h1⟩ := h.sup
  obtain ⟨F, hF⟩ := h.tail (ε / 4) (by positivity)
  have hc : ∀ᶠ n in atTop, ∀ w ∈ F, ‖ep n w - 1‖ < ε / (2 * (K + 1)) := (Filter.eventually_all_finset F).2 fun w _ =>
    (ep_lim hB hψ w).eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1, hF, hc] with n h1 hF hc z hz x
  have h3 : ∀ y, ‖N n z.1 z.2 x y‖ * ‖ψ n y - ψ n x‖ ≤ ‖N n z.1 z.2 x y‖ * (ε / (2 * (K + 1))) + (if Near (R.L n) F x y then 0 else ‖N n z.1 z.2 x y‖) * 2 := fun y => by
    split_ifs with hy
    · obtain ⟨w, hw, rfl⟩ := hy
      rw [zero_mul, add_zero, hψ.shift]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [show ep n w * ψ n x - ψ n x = (ep n w - 1) * ψ n x by ring, norm_mul, hψ.norm_one, mul_one]
      exact (hc w hw).le
    · have : ‖ψ n y - ψ n x‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hψ.norm_one, hψ.norm_one]; norm_num)
      have a1 := mul_le_mul_of_nonneg_left this (norm_nonneg (N n z.1 z.2 x y))
      have a2 : 0 ≤ ‖N n z.1 z.2 x y‖ * (ε / (2 * (K + 1))) := by positivity
      linarith
  refine (Finset.sum_le_sum fun y _ => h3 y).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have a1 := mul_le_mul_of_nonneg_right (h1 z hz x) (show 0 ≤ ε / (2 * (K + 1)) by positivity)
  have a2 : K * (ε / (2 * (K + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  linarith [hF z hz x]

end LocKer

/-! ### The Green matrix at a fixed stage -/

lemma Loc.det (hB : R.Basic) {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) : R.Loc fun n _ _ _ => (a n : ℂ) := by
  refine Loc.of_unif hB (B := |a₀| + 1) (by positivity) ?_ fun ε hε => ⟨fun _ _ _ _ => (a₀ : ℂ), Loc.const hB _, ?_⟩
  · filter_upwards [ha.abs.eventually (gt_mem_nhds (lt_add_one |a₀|))] with n hn z _ x
    rw [Complex.norm_real]; exact hn.le
  · filter_upwards [(tendsto_iff_dist_tendsto_zero.1 ha).eventually (gt_mem_nhds hε)] with n hn z _ x
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact hn.le

lemma Loc.g (h : R.Ctx c C θ e δ) (s : ℕ) (w : Site3D) : R.Loc fun n ω E x => (R.st n s ω E).g x (x + projTorus (R.L n) w) := by
  refine (Loc.env h.bs (R.mg s w)).congr ?_
  filter_upwards [h.pr.marks s, canon_ev w (L_lim h.bs)] with n h1 h2 z hz x
  rw [(h1 z hz x).2.2.2 w, ite_eq_left h2]

lemma Loc.maskS (h : R.Ctx c C θ e δ) (s : ℕ) : R.Loc fun n ω E x => if x ∈ (R.st n s ω E).D then (1 : ℂ) else 0 := by
  refine (Loc.env h.bs ⟨fun y => (R.mD s y : ℂ), by fun_prop⟩).congr ?_
  filter_upwards [h.pr.marks s] with n h1 z hz x
  change _ = ((R.mD s (R.X n z.1 z.2 x) : ℝ) : ℂ)
  rw [(h1 z hz x).1]; split_ifs <;> simp

lemma Loc.aS (h : R.Ctx c C θ e δ) (s : ℕ) : R.Loc fun n ω E x => ((R.st n s ω E).a x : ℂ) := by
  refine (Loc.env h.bs ⟨fun y => (R.mA s y : ℂ), by fun_prop⟩).congr ?_
  filter_upwards [h.pr.marks s] with n h1 z hz x
  change _ = ((R.mA s (R.X n z.1 z.2 x) : ℝ) : ℂ)
  rw [(h1 z hz x).2.1]

open Classical in
/-- **Tails of the Green matrix at a fixed stage.** -/
theorem tail_g (h : R.Ctx c C θ e δ) (s : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ F : Finset Site3D, ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x,
    ∑ y, (if Near (R.L n) F x y then 0 else ‖(R.st n s z.1 z.2).g x y‖ ^ 2) ≤ ε := by
  obtain ⟨b, h1, h2⟩ := h.pr.tail s
  obtain ⟨F, hF⟩ := summable_iff_vanishing.1 h1 (Metric.ball 0 ε) (Metric.ball_mem_nhds _ hε)
  refine ⟨F, ?_⟩
  filter_upwards [h.pr.marks s] with n hm z hz x
  have hb : ∀ w, 0 ≤ b w := fun w => (sq_nonneg _).trans (h2 w (R.X n z.1 z.2 x))
  have e1 : ∑ y, (if Near (R.L n) F x y then 0 else ‖(R.st n s z.1 z.2).g x y‖ ^ 2) =
      ∑ y, (if Near (R.L n) F x (x + y) then 0 else ‖(R.st n s z.1 z.2).g x (x + y)‖ ^ 2) :=
    (Equiv.sum_comp (Equiv.addLeft x) fun y => if Near (R.L n) F x y then 0 else ‖(R.st n s z.1 z.2).g x y‖ ^ 2).symm
  rw [e1]
  have h3 : ∀ y, (if Near (R.L n) F x (x + y) then 0 else ‖(R.st n s z.1 z.2).g x (x + y)‖ ^ 2) ≤ if torusRep (R.L n) y ∈ F then 0 else b (torusRep (R.L n) y) := fun y => by
    by_cases hy : torusRep (R.L n) y ∈ F
    · rw [ite_eq_left (show Near (R.L n) F x (x + y) from ⟨_, hy, by rw [projTorus_torusRep]⟩), ite_eq_left hy]
    · rw [ite_eq_right hy]
      split_ifs
      · exact hb _
      · have := h2 (torusRep (R.L n) y) (R.X n z.1 z.2 x)
        rwa [(hm z hz x).2.2.2, ite_eq_left (by unfold Canon; rw [projTorus_torusRep]), projTorus_torusRep] at this
  refine (Finset.sum_le_sum fun y _ => h3 y).trans ?_
  have e2 : ∑ y, (if torusRep (R.L n) y ∈ F then 0 else b (torusRep (R.L n) y)) = ∑ y ∈ Finset.univ.filter (fun y => torusRep (R.L n) y ∉ F), b (torusRep (R.L n) y) := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> rfl
  rw [e2, ← Finset.sum_image (f := b) (g := torusRep (R.L n)) fun a _ a' _ haa => torusRep_injective (R.L n) haa]
  have h4 := hF (((Finset.univ.filter fun y => torusRep (R.L n) y ∉ F)).image (torusRep (R.L n))) (Finset.disjoint_left.2 fun w hw => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw; exact (Finset.mem_filter.1 hy).2)
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at h4
  refine le_trans (Finset.sum_le_sum fun w _ => ?_) ((le_abs_self _).trans h4.le)
  nlinarith [hb w, sq_nonneg (siteNorm w), mul_nonneg (sq_nonneg (siteNorm w)) (hb w)]

open Classical in
/-- Tails after a shift of the second argument, on a common finite set. -/
lemma tail_g2 (h : R.Ctx c C θ e δ) (s : ℕ) (o : Site3D) {ε : ℝ} (hε : 0 < ε) : ∃ F : Finset Site3D, ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x,
    ∑ y, (if Near (R.L n) F x y then 0 else ‖(R.st n s z.1 z.2).g x y‖ ^ 2) ≤ ε ∧
    ∑ y, (if Near (R.L n) F x y then 0 else ‖(R.st n s z.1 z.2).g x (y + projTorus (R.L n) o)‖ ^ 2) ≤ ε ∧
    ∑ y, (if Near (R.L n) F x y then 0 else ‖(R.st n s z.1 z.2).g (x + projTorus (R.L n) o) y‖ ^ 2) ≤ ε := by
  obtain ⟨F, hF⟩ := tail_g h s hε
  refine ⟨F ∪ F.image (fun w => w - o) ∪ F.image (fun w => w + o), ?_⟩
  filter_upwards [hF] with n hF z hz x
  set G := F ∪ F.image (fun w => w - o) ∪ F.image (fun w => w + o) with hG
  have g1 : ∀ y, Near (R.L n) F x y → Near (R.L n) G x y := fun y => Near.mono (Finset.subset_union_left.trans Finset.subset_union_left)
  have g2 : ∀ y, Near (R.L n) F x (y + projTorus (R.L n) o) → Near (R.L n) G x y := by
    rintro y ⟨w, hw, e⟩
    refine ⟨w - o, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)), ?_⟩
    have := projTorus_add' (R.L n) (w - o) o
    rw [sub_add_cancel] at this
    rw [this, ← add_assoc] at e
    exact add_right_cancel e
  have g3 : ∀ y, Near (R.L n) F (x + projTorus (R.L n) o) y → Near (R.L n) G x y := by
    rintro y ⟨w, hw, e⟩
    refine ⟨w + o, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw), ?_⟩
    rw [e, projTorus_add', add_assoc, add_comm (projTorus _ o)]
  have mon : ∀ {P Q : Prop} [Decidable P] [Decidable Q] {a : ℝ}, (P → Q) → 0 ≤ a → (if Q then 0 else a) ≤ if P then 0 else a := by
    intro P Q _ _ a hPQ ha
    by_cases hp : P
    · rw [ite_eq_left (hPQ hp), ite_eq_left hp]
    · rw [ite_eq_right hp]; split_ifs
      · exact ha
      · exact le_rfl
  refine ⟨(Finset.sum_le_sum fun y _ => mon (g1 y) (sq_nonneg _)).trans (hF z hz x), ?_,
    (Finset.sum_le_sum fun y _ => mon (g3 y) (sq_nonneg _)).trans (hF z hz _)⟩
  refine (Finset.sum_le_sum fun y _ => mon (g2 y) (sq_nonneg _)).trans (le_trans (le_of_eq ?_) (hF z hz x))
  exact Equiv.sum_comp (Equiv.addRight (projTorus (R.L n) o)) fun y => if Near (R.L n) F x y then 0 else ‖(R.st n s z.1 z.2).g x y‖ ^ 2

variable {k : ℕ} (sh : Fin k → Shape)

/-- Entries of the measurement kernel of a fixed stage, one shape at a time. -/
def Bk (R : RunData σ u v) (s : ℕ) (m : Fin k) (n : ℕ) (ω : R.Ω) (E : ℝ) (x i : Torus3D (R.L n)) : ℂ := ((R.st n s ω E).B sh (R.t n s) x (i, m) : ℂ)

/-- The transposed kernel. -/
def Bt (R : RunData σ u v) (s : ℕ) (m : Fin k) (n : ℕ) (ω : R.Ω) (E : ℝ) (i x : Torus3D (R.L n)) : ℂ := ((R.st n s ω E).B sh (R.t n s) x (i, m) : ℂ)

lemma t_bdd (hB : R.Basic) (s : ℕ) : ∀ᶠ n in atTop, R.t n s ≤ R.τ s + 1 := (hB.t_lim s).eventually_le_const (lt_add_one _)

lemma Bk_le (h : R.Ctx c C θ e δ) {s n : ℕ} (hs : s ≤ R.M n) (ht : R.t n s ≤ R.τ s + 1) (m : Fin k) {z : R.Ω × ℝ} (hz : z ∈ R.S n) (x i : Torus3D (R.L n)) :
    ‖R.Bk sh s m n z.1 z.2 x i‖ ≤ C * (R.τ s + 1) * (2 * ‖(R.st n s z.1 z.2).g x i‖ ^ 2 + 2 * ‖(R.st n s z.1 z.2).g x (i + projTorus (R.L n) (sh m).1)‖ ^ 2) := by
  have hk := h.krecs hs hz
  have h1 := hk.B_le sh x (i, m)
  rw [Bk, Complex.norm_real, Real.norm_of_nonneg (hk.B_nonneg sh x (i, m))]
  refine h1.trans ?_
  rw [mulVec_row, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h.C0.le
  exact mul_le_mul ht (ite_sq_le (P := i ∈ (R.st n s z.1 z.2).D ∧ i + projTorus (R.L n) (sh m).1 ∈ (R.st n s z.1 z.2).D) _ _ _ (norm_coef (sh m).2)) (sq_nonneg _)
    ((h.bs.t_pos n s).le.trans ht)

/-- Local form of one entry: `f (conj f)` with `f` a sum of two entries of the Green matrix. -/
lemma Bk_eq (s : ℕ) (m : Fin k) (n : ℕ) (ω : R.Ω) (E : ℝ) (x i : Torus3D (R.L n)) :
    R.Bk sh s m n ω E x i = (R.t n s : ℂ) * ((R.st n s ω E).a x : ℂ) * (((if i ∈ (R.st n s ω E).D then (1 : ℂ) else 0) * (if i + projTorus (R.L n) (sh m).1 ∈ (R.st n s ω E).D then (1 : ℂ) else 0)) *
      (((R.st n s ω E).g x i + coef (sh m).2 * (R.st n s ω E).g x (i + projTorus (R.L n) (sh m).1)) *
        conj ((R.st n s ω E).g x i + coef (sh m).2 * (R.st n s ω E).g x (i + projTorus (R.L n) (sh m).1)))) := by
  rw [Bk, StageRec.B, mulVec_row]
  dsimp only
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  by_cases h1 : i ∈ (R.st n s ω E).D
  · by_cases h2 : i + projTorus (R.L n) (sh m).1 ∈ (R.st n s ω E).D
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

lemma B_sup (h : R.Ctx c C θ e δ) {s n : ℕ} (hs : s ≤ R.M n) (m : Fin k) {z : R.Ω × ℝ} (hz : z ∈ R.S n) (x : Torus3D (R.L n)) :
    ∑ y, ‖R.Bk sh s m n z.1 z.2 x y‖ ≤ KK c C k ∧ ∑ y, ‖R.Bt sh s m n z.1 z.2 x y‖ ≤ KK c C k := by
  obtain ⟨h1, h2⟩ := (h.krecs hs hz).supB sh
  refine ⟨le_trans ?_ (h1.2 x), h2.2 (x, m)⟩
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun y _ => Finset.single_le_sum (f := fun m' => ‖toC ((R.st n s z.1 z.2).B sh (R.t n s)) x (y, m')‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ m)

lemma sum_tail2 {ι : Type*} [Fintype ι] {P : ι → Prop} [DecidablePred P] {f g h : ι → ℝ} {K a b : ℝ} (hf : ∀ i, f i ≤ K * (2 * g i + 2 * h i)) (hK : 0 ≤ K)
    (hg : ∑ i, (if P i then 0 else g i) ≤ a) (hh : ∑ i, (if P i then 0 else h i) ≤ b) : ∑ i, (if P i then 0 else f i) ≤ K * (2 * a + 2 * b) := by
  have h1 : ∀ i, (if P i then 0 else f i) ≤ K * (2 * (if P i then 0 else g i) + 2 * (if P i then 0 else h i)) := fun i => by
    split_ifs
    · simp
    · exact hf i
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.mul_sum, sum_two]
  exact mul_le_mul_of_nonneg_left (by linarith) hK

omit R in
lemma quarter {K ε : ℝ} (hK : K ≠ 0) : K * (2 * (ε / (4 * K)) + 2 * (ε / (4 * K))) = ε := by field_simp; ring

/-- **The measurement kernel of a fixed stage is local.** -/
theorem locKer_B (h : R.Ctx c C θ e δ) (s : ℕ) (m : Fin k) : R.LocKer (R.Bk sh s m) where
  tail ε hε := by
    classical
    have hK : 0 < C * (R.τ s + 1) := mul_pos h.C0 (by linarith [h.bs.τ_pos s])
    obtain ⟨F, hF⟩ := tail_g2 h s (sh m).1 (ε := ε / (4 * (C * (R.τ s + 1)))) (by positivity)
    refine ⟨F, ?_⟩
    filter_upwards [hF, h.bs.M_lim.eventually_ge_atTop s, t_bdd h.bs s] with n hF hs ht z hz x
    obtain ⟨a1, a2, -⟩ := hF z hz x
    refine (sum_tail2 (fun i => Bk_le sh h hs ht m hz x i) hK.le a1 a2).trans (le_of_eq (quarter hK.ne'))
  loc w := by
    have hP := h.pr
    have hD := Loc.maskS h s
    have h1 := (hD.shift hP w).mul (hD.shift hP (w + (sh m).1))
    have h2 := (Loc.g h s w).add ((Loc.g h s (w + (sh m).1)).smul h.bs (coef (sh m).2))
    refine (((Loc.det h.bs (h.bs.t_lim s)).mul (Loc.aS h s)).mul (h1.mul (h2.mul h2.conj))).congr (Eventually.of_forall fun n z hz x => ?_)
    rw [Bk_eq, projTorus_add', add_assoc x]
  sup := ⟨KK c C k, by
      unfold KK G2; have := h.c0; have := h.C0; positivity, by
      filter_upwards [h.bs.M_lim.eventually_ge_atTop s] with n hs z hz x
      exact (B_sup sh h hs m hz x).1⟩

/-- **The transposed measurement kernel of a fixed stage is local.** -/
theorem locKer_Bt (h : R.Ctx c C θ e δ) (s : ℕ) (m : Fin k) : R.LocKer (R.Bt sh s m) where
  tail ε hε := by
    classical
    have hK : 0 < C * (R.τ s + 1) := mul_pos h.C0 (by linarith [h.bs.τ_pos s])
    obtain ⟨F, hF⟩ := tail_g2 h s (sh m).1 (ε := ε / (4 * (C * (R.τ s + 1)))) (by positivity)
    refine ⟨F, ?_⟩
    filter_upwards [hF, h.bs.M_lim.eventually_ge_atTop s, t_bdd h.bs s] with n hF hs ht z hz x
    obtain ⟨a1, -, a3⟩ := hF z hz x
    have hg := (h.krecs hs hz).g_symm
    refine (sum_tail2 (fun y => ?_) hK.le a1 a3).trans (le_of_eq ?_)
    · rw [hg x y, hg (x + _) y]; exact Bk_le sh h hs ht m hz y x
    · exact quarter hK.ne'
  loc w := by
    have hP := h.pr
    have hD := Loc.maskS h s
    have h1 := hD.mul (hD.shift hP (sh m).1)
    have h2 := (Loc.g h s w).add (((Loc.g h s (w - (sh m).1)).shift hP (sh m).1).smul h.bs (coef (sh m).2))
    refine (((Loc.det h.bs (h.bs.t_lim s)).mul ((Loc.aS h s).shift hP w)).mul (h1.mul (h2.mul h2.conj))).congr ?_
    filter_upwards [h.bs.M_lim.eventually_ge_atTop s] with n hs z hz x
    have hg := (h.krecs hs hz).g_symm
    have e1 : x + projTorus (R.L n) (sh m).1 + projTorus (R.L n) (w - (sh m).1) = x + projTorus (R.L n) w := by
      rw [add_assoc, ← projTorus_add', add_sub_cancel]
    have e2 := Bk_eq sh s m n z.1 z.2 (x + projTorus (R.L n) w) x
    rw [hg (x + projTorus (R.L n) w) x, hg (x + projTorus (R.L n) w) (x + projTorus (R.L n) (sh m).1)] at e2
    rw [e1]; exact e2
  sup := ⟨KK c C k, by
      unfold KK G2; have := h.c0; have := h.C0; positivity, by
      filter_upwards [h.bs.M_lim.eventually_ge_atTop s] with n hs z hz x
      exact (B_sup sh h hs m hz x).2⟩

end RunData

end

end Anderson3D.Diffu
