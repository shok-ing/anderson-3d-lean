import Anderson3D.DiffuEnv
import Anderson3D.DiffuExactRun
import Anderson3D.DiffuPrefixW
import Anderson3D.PrefixRuleCuts

/-!
# Marks computed from the stored records near a site

* `EnvSp.exists_unif` : a function of finitely many coordinates of an environment changes little if these coordinates do.
* `EnvSp.clamp` : a number, moved to the nearest point of a ball.
* `locMark S R M x` : the marks of one stage at the site `x`, with the local fields `locR S R M`, `locA`, `locG` in place of the
  exact ones; `locMark_erase` : the exact fields of `S` are not read.
* `locEnv` : the environment with these marks, clamped; it is defined for every sequence of states, also for states of no run.
* `locMark_near` : the local marks are close to the exact ones if `LocGood` holds.
* `locMark_chart`, `locEnv_chart` : **locality and covariance**.  Equal records in the balls of radius `r` about two roots of one torus give
  equal local environments, up to the displacements and stages that are read.  The case of equal roots is included.
-/

namespace Anderson3D.Diffu.EnvSp

open Set Filter Topology MeasureTheory Metric
open Anderson3D Anderson3D.Operator

noncomputable section

variable {C : ℝ} {b : ℕ → Site3D → ℝ}

/-- **Uniform continuity on finitely many coordinates.** -/
theorem exists_unif (G : C(EnvSp C b, ℝ)) (I : Finset (Site3D × ℕ × MarkIx)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y y' : EnvSp C b, (∀ q ∈ I, ‖(y q : ℂ) - y' q‖ ≤ δ) → |G (keep I y) - G (keep I y')| ≤ ε := by
  by_contra hcon
  push Not at hcon
  choose! y y' h1 h2 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨z, -, hz⟩ := (isCompact_univ (X := EnvSp C b)).ultrafilter_le_nhds (U.map y) (by simp)
  obtain ⟨z', -, hz'⟩ := (isCompact_univ (X := EnvSp C b)).ultrafilter_le_nhds (U.map y') (by simp)
  have hy : Tendsto y U (𝓝 z) := hz
  have hy' : Tendsto y' U (𝓝 z') := hz'
  have key : keep I z = keep I z' := keep_congr fun q hq => by
    have h3 : Tendsto (fun n => ‖(y n q : ℂ) - y' n q‖) U (𝓝 ‖(z q : ℂ) - z' q‖) :=
      ((((continuous_coord q).tendsto z).comp hy).sub (((continuous_coord q).tendsto z').comp hy')).norm
    have h4 : Tendsto (fun n => ‖(y n q : ℂ) - y' n q‖) U (𝓝 0) :=
      squeeze_zero (fun n => norm_nonneg _) (fun n => h1 n q hq) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU)
    exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique h3 h4)))
  have h5 : Tendsto (fun n => |G (keep I (y n)) - G (keep I (y' n))|) U (𝓝 |G (keep I z) - G (keep I z')|) :=
    (((G.continuous.comp (continuous_keep I)).tendsto z).comp hy |>.sub
      (((G.continuous.comp (continuous_keep I)).tendsto z').comp hy')).abs
  rw [key, sub_self, abs_zero] at h5
  obtain ⟨n, hn⟩ := (h5.eventually_lt_const hε).exists
  exact absurd (h2 n) (not_lt.2 hn.le)

/-- A number, moved to the ball of radius `r` along its ray. -/
def clamp {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : closedBall (0 : ℂ) r :=
  ⟨if ‖z‖ ≤ r then z else ((r / ‖z‖ : ℝ) : ℂ) * z, by
    rw [mem_closedBall, dist_zero_right]
    split_ifs with h
    · exact h
    · have h0 : 0 < ‖z‖ := hr.trans_lt (not_le.1 h)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']⟩

/-- Clamping costs at most a factor `2` in the distance to points of the ball. -/
lemma clamp_near {r : ℝ} (hr : 0 ≤ r) {z w : ℂ} (hw : ‖w‖ ≤ r) : ‖(clamp hr z : ℂ) - w‖ ≤ 2 * ‖z - w‖ := by
  unfold clamp
  dsimp only
  split_ifs with h
  · linarith [norm_nonneg (z - w)]
  · have h0 : 0 < ‖z‖ := hr.trans_lt (not_le.1 h)
    have h1 : ‖((r / ‖z‖ : ℝ) : ℂ) * z - z‖ = ‖z‖ - r := by
      rw [show ((r / ‖z‖ : ℝ) : ℂ) * z - z = ((r / ‖z‖ - 1 : ℝ) : ℂ) * z by push_cast; ring, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (by rw [sub_nonpos, div_le_one h0]; exact (not_le.1 h).le)]
      field_simp
      ring
    have h2 : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
    have h3 := norm_sub_le_norm_sub_add_norm_sub (((r / ‖z‖ : ℝ) : ℂ) * z) z w
    linarith

end

end Anderson3D.Diffu.EnvSp

namespace Anderson3D.DiffuEx

open scoped BigOperators Matrix
open Set Metric
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.Operator Anderson3D.GapLoc Anderson3D.SweepReset
open Anderson3D.AugSweep Anderson3D.PrefixTree Anderson3D.PrefixRule Anderson3D.Diffu
open AndersonTools

noncomputable section

/-! ## The marks of one state -/

section Marks

variable {L : ℕ} [NeZero L]

/-- **The local marks**: mask, `|A|`, damping, sign of the report, field, row of the Green matrix. -/
def locMark (S : GlobalStageState L) (R M : ℕ) (x : Torus3D L) : MarkIx → ℂ
  | .inl i => ![(if x ∈ S.activeSet then 1 else 0), ((if x ∈ S.activeSet then ‖locA S R M x‖ else 0 : ℝ) : ℂ),
      ((if x ∈ S.activeSet then (locR S R M x).im else 0 : ℝ) : ℂ), (recV S x : ℂ), if x ∈ S.activeSet then locR S R M x else 0] i
  | .inr w => if Canon L w ∧ x ∈ S.activeSet ∧ x + projTorus L w ∈ S.activeSet then locG S R M x (x + projTorus L w) else 0

/-- The state without its exact fields. -/
abbrev bare (S : GlobalStageState L) : GlobalStageState L := withR S fun _ => 0

/-- **The exact fields are not read.** -/
theorem locMark_erase (S : GlobalStageState L) (R M : ℕ) (x : Torus3D L) : locMark (bare S) R M x = locMark S R M x := rfl

/-- **The local marks are close to the exact ones.** -/
theorem locMark_near {S : GlobalStageState L} {R M : ℕ} {ε Ma C : ℝ} (h : LocGood S R M ε) (ht : 0 < S.t) (ht1 : S.t ≤ 1)
    (hε : 0 ≤ ε) (ha : ∀ x ∈ S.activeSet, |(S.site x).a| ≤ Ma) (hr : ∀ x ∈ S.activeSet, ‖(S.site x).rExact‖ ≤ C)
    (hl : ∀ x ∈ S.activeSet, ‖locR S R M x‖ ≤ C) (x : Torus3D L) (i : MarkIx) :
    ‖locMark S R M x i - EnvSp.raw (AugSweep.recOf S) (recW S) (recV S) x i‖ ≤ max 1 (2 * Ma + 2 * C) * ε := by
  have h1 : ε ≤ max 1 (2 * Ma + 2 * C) * ε := le_mul_of_one_le_left hε (le_max_left _ _)
  have h2 : (2 * Ma + 2 * C) * ε ≤ max 1 (2 * Ma + 2 * C) * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε
  have h0 : 0 ≤ max 1 (2 * Ma + 2 * C) * ε := hε.trans h1
  rcases i with i | w
  · fin_cases i
    · change ‖(if x ∈ S.activeSet then (1 : ℂ) else 0) - (if x ∈ S.activeSet then (1 : ℂ) else 0)‖ ≤ _
      rwa [sub_self, norm_zero]
    · change ‖((if x ∈ S.activeSet then ‖locA S R M x‖ else 0 : ℝ) : ℂ) - ((if x ∈ S.activeSet then ‖S.siteA x‖ else 0 : ℝ) : ℂ)‖ ≤ _
      rw [← Complex.ofReal_sub, Complex.norm_real]
      split_ifs with hx
      · exact ((abs_norm_sub_norm_le _ _).trans (h.siteA ht ht1 hε hx (ha x hx) (hr x hx) (hl x hx))).trans h2
      · rwa [sub_self, norm_zero]
    · change ‖((if x ∈ S.activeSet then (locR S R M x).im else 0 : ℝ) : ℂ) -
        ((if x ∈ S.activeSet then (S.site x).rExact.im else 0 : ℝ) : ℂ)‖ ≤ _
      rw [← Complex.ofReal_sub, Complex.norm_real]
      split_ifs with hx
      · rw [← Complex.sub_im]
        exact ((Complex.abs_im_le_norm _).trans (h.field x hx)).trans h1
      · rwa [sub_self, norm_zero]
    · change ‖(recV S x : ℂ) - (recV S x : ℂ)‖ ≤ _
      rwa [sub_self, norm_zero]
    · change ‖(if x ∈ S.activeSet then locR S R M x else 0) - (if x ∈ S.activeSet then (S.site x).rExact else 0)‖ ≤ _
      split_ifs with hx
      · exact (h.field x hx).trans h1
      · rwa [sub_self, norm_zero]
  · change ‖(if Canon L w ∧ x ∈ S.activeSet ∧ x + projTorus L w ∈ S.activeSet then locG S R M x (x + projTorus L w) else 0) -
      (if Canon L w then (if x ∈ S.activeSet ∧ x + projTorus L w ∈ S.activeSet then S.fullRes x (x + projTorus L w) else 0) else 0)‖ ≤ _
    by_cases hw : Canon L w
    · by_cases hx : x ∈ S.activeSet ∧ x + projTorus L w ∈ S.activeSet
      · rw [ite_eq_left ⟨hw, hx⟩, ite_eq_left hw, ite_eq_left hx]
        exact (h.entry x hx.1 _ hx.2).trans h1
      · rw [ite_eq_right fun h => hx h.2, ite_eq_left hw, ite_eq_right hx, sub_self, norm_zero]; exact h0
    · rw [ite_eq_right fun h => hw h.1, ite_eq_right hw, sub_self, norm_zero]; exact h0

/-- **The local environment** of a sequence of states, clamped to the space. -/
def locEnv (C : ℝ) (b : ℕ → Site3D → ℝ) (S : ℕ → GlobalStageState L) (R M : ℕ → ℕ) (x : Torus3D L) : EnvSp C b := fun q =>
  EnvSp.clamp (markRad_nonneg C b q.2.1 q.2.2) (locMark (S q.2.1) (R q.2.1) (M q.2.1) (x + projTorus L q.1) q.2.2)

/-- States with the same stored records, clocks and energies have the same local marks. -/
theorem locMark_rec {S S' : GlobalStageState L} (ht : S.t = S'.t) (hE : S.E = S'.E)
    (h : ∀ i, eraseExact (S.site i) = eraseExact (S'.site i)) (hL : 3 ≤ L) (R M : ℕ) (x : Torus3D L) :
    locMark S R M x = locMark S' R M x := by
  have hs : ∀ v, (bare S).site v = (bare S').site v := h
  rw [← locMark_erase S, ← locMark_erase S']
  have hA : (bare S).activeSet = (bare S').activeSet := by
    unfold GlobalStageState.activeSet
    exact Finset.filter_congr fun v _ => by rw [hs v]
  have hR := locR_congr hL (S := bare S) (S' := bare S') ht hE R M x fun v _ => hs v
  have hG := fun y => locG_congr hL (S := bare S) (S' := bare S') ht hE R M x y fun v _ => hs v
  have ha : locA (bare S) R M x = locA (bare S') R M x := by
    unfold locA; rw [hs x, hR, show (bare S).t = (bare S').t from ht]
  have hV : recV (bare S) x = recV (bare S') x := by unfold recV; rw [hs x]
  funext i
  unfold locMark
  rcases i with i | w
  · dsimp only; rw [hA, hR, ha, hV]
  · dsimp only; rw [hA, hG]

end Marks

/-! ## Locality and covariance -/

section Chart

variable {P : ScaleParams} {H : HorizonConfig P}

/-- The marks of a translated state. -/
lemma locMark_shift {d : Torus3D H.L} {g g' : GlobalStageState H.L} (hg : ShF d g.site g'.site) (ht : g'.t = g.t) (hE : g'.E = g.E)
    (R M : ℕ) (x : Torus3D H.L) : locMark g' R M (x + d) = locMark g R M x := by
  have hA := active_shift hg
  have hR : ShF d (locR g R M) (locR g' R M) := storedReset_shift hg ht hE (fun x => l1B_shift d x R) M
  have hG : ShM d (locG g R M) (locG g' R M) := fun x y => by
    unfold locG
    rw [ht]
    exact boxRes_shift (l1B_shift d x R) (g := withR g (locR g R M)) (g' := withR g' (locR g' R M))
      (fun y => by unfold withR; dsimp only; rw [hg y, hR y]) hE (fun _ => rfl) g.t x y
  have ha : locA g' R M (x + d) = locA g R M x := by unfold locA; rw [hg x, hR x, ht]
  have hV : recV g' (x + d) = recV g x := by unfold recV; rw [hg x]
  funext i
  unfold locMark
  rcases i with i | w
  · dsimp only
    rw [hR x, ha, hV]
    simp only [hA x]
  · dsimp only
    rw [add_right_comm, hG]
    simp only [hA x, hA (x + projTorus H.L w)]

/-- Radius read by a mark. -/
def markReach (R M : ℕ) : MarkIx → ℕ
  | .inl _ => (M + 2) * R
  | .inr w => (M + 2) * R + dZ 0 w

/-- The marks at `x` read the records in a ball. -/
lemma locMark_congr {S S' : GlobalStageState H.L} (ht : S.t = S'.t) (hE : S.E = S'.E) (R M : ℕ) (t : Fin 3 → ℤ) (z : Fin 3 → ℤ)
    (i : MarkIx) (h : ∀ v, dZ z v ≤ markReach R M i → S.site (coordChart 0 t v) = S'.site (coordChart 0 t v)) :
    locMark S R M (coordChart 0 t z) i = locMark S' R M (coordChart 0 t z) i := by
  have hL : 3 ≤ H.L := by have := H.hL_ge8; omega
  have hr : (M + 2) * R ≤ markReach R M i := by cases i <;> simp [markReach]
  have hball : ∀ v ∈ l1B (coordChart 0 t z) ((M + 2) * R), S.site v = S'.site v := fun v hv => by
    obtain ⟨w, hw, rfl⟩ := (linf_chart_iff 0 t z _ v).1 ((SweepReset.torusLinfDist_le_torusL1Dist _ v).trans (mem_l1B.1 hv))
    exact h w (hw.trans hr)
  have h0 := hball _ (self_mem_l1B _ _)
  have hA : ∀ v, S.site v = S'.site v → (v ∈ S.activeSet ↔ v ∈ S'.activeSet) := fun v hv => by
    rw [GapLoc.mem_active_iff, GapLoc.mem_active_iff, hv]
  have hR := locR_congr hL ht hE R M (coordChart 0 t z) fun v hv =>
    hball v (l1B_mono (Nat.mul_le_mul_right _ (by omega)) hv)
  have hG := fun y => locG_congr hL ht hE R M (coordChart 0 t z) y hball
  have ha : locA S R M (coordChart 0 t z) = locA S' R M (coordChart 0 t z) := by unfold locA; rw [h0, hR, ht]
  have hV : recV S (coordChart 0 t z) = recV S' (coordChart 0 t z) := by unfold recV; rw [h0]
  unfold locMark
  rcases i with i | w
  · dsimp only
    rw [hR, ha, hV]
    simp only [hA _ h0]
  · dsimp only
    have e : coordChart (0 : Torus3D H.L) t z + projTorus H.L w = coordChart 0 t (z + w) := by
      funext a
      change (0 : Torus3D H.L) a + ((z a + t a : ℤ) : ZMod H.L) + ((w a : ℤ) : ZMod H.L) =
        (0 : Torus3D H.L) a + (((z a + w a) + t a : ℤ) : ZMod H.L)
      push_cast; ring
    have hw : S.site (coordChart 0 t z + projTorus H.L w) = S'.site (coordChart 0 t z + projTorus H.L w) := by
      rw [e]
      refine h _ ?_
      change dZ z (z + w) ≤ (M + 2) * R + dZ 0 w
      refine le_trans (dZ_le.2 fun a => ?_) (Nat.le_add_left _ _)
      have := dZ_le.1 (le_refl (dZ 0 w)) a
      simp only [Pi.zero_apply, Pi.add_apply] at this ⊢
      omega
    rw [hG]
    simp only [hA _ h0, hA _ hw]

/-- **Two roots, one state each**: equal records in the balls about the roots give equal marks. -/
theorem locMark_chart {t t' : Fin 3 → ℤ} (τ e : ℝ) {q q' : Torus3D H.L → SRec} (R M : ℕ) (z : Fin 3 → ℤ) (i : MarkIx)
    (h : ∀ v, dZ z v ≤ markReach R M i → q (coordChart 0 t v) = q' (coordChart 0 t' v)) :
    locMark (recEnv τ e q) R M (coordChart 0 t z) i = locMark (recEnv τ e q') R M (coordChart 0 t' z) i := by
  obtain ⟨p, hp⟩ : ∃ p : Torus3D H.L → SRec, p = fun y => q (y - dv H.L t t') := ⟨_, rfl⟩
  have h1 : ShF (dv H.L t t') (recEnv τ e q).site (recEnv τ e p).site := fun x => by
    change (p (x + dv H.L t t')).site = (q x).site
    rw [hp]; dsimp only; rw [add_sub_cancel_right]
  rw [← locMark_shift h1 rfl rfl R M (coordChart 0 t z), ← chart_dv]
  refine locMark_congr (S := recEnv τ e p) (S' := recEnv τ e q') rfl rfl R M t' z i fun v hv => ?_
  change (p (coordChart 0 t' v)).site = (q' (coordChart 0 t' v)).site
  rw [hp, ← h v hv]; dsimp only
  rw [chart_dv 0 t t' v, add_sub_cancel_right]

/-- Radius read by a finite set of coordinates. -/
def envReach (I : Finset (Site3D × ℕ × MarkIx)) (R M : ℕ → ℕ) : ℕ :=
  I.sup fun q => dZ 0 q.1 + markReach (R q.2.1) (M q.2.1) q.2.2

/-- Largest stage in a finite set of coordinates. -/
def envStage (I : Finset (Site3D × ℕ × MarkIx)) : ℕ := I.sup fun q => q.2.1

/-- **Locality and covariance of the local environment.** -/
theorem locEnv_chart (C : ℝ) (b : ℕ → Site3D → ℝ) (τ : ℕ → ℝ) (e : ℝ) (R M : ℕ → ℕ) (I : Finset (Site3D × ℕ × MarkIx))
    {t t' : Fin 3 → ℤ} {p p' : ℕ → Torus3D H.L → SRec}
    (h : ∀ s ≤ envStage I, ∀ v, dZ 0 v ≤ envReach I R M → p s (coordChart 0 t v) = p' s (coordChart 0 t' v)) :
    EnvSp.keep I (locEnv C b (fun s => recEnv (τ s) e (p s)) R M (projTorus H.L t)) =
      EnvSp.keep I (locEnv C b (fun s => recEnv (τ s) e (p' s)) R M (projTorus H.L t')) := by
  refine EnvSp.keep_congr fun q hq => ?_
  have e1 : ∀ t : Fin 3 → ℤ, projTorus H.L t + projTorus H.L q.1 = coordChart 0 t q.1 := fun t => by
    funext a
    change ((t a : ℤ) : ZMod H.L) + ((q.1 a : ℤ) : ZMod H.L) = (0 : Torus3D H.L) a + ((q.1 a + t a : ℤ) : ZMod H.L)
    rw [Pi.zero_apply, zero_add]; push_cast; ring
  unfold locEnv
  rw [e1, e1]
  refine congrArg _ (locMark_chart (τ q.2.1) e _ _ q.1 q.2.2 fun v hv => h _ (Finset.le_sup (f := fun q => q.2.1) hq) v ?_)
  exact (dZ_triangle le_rfl hv).trans
    (Finset.le_sup (f := fun q : Site3D × ℕ × MarkIx => dZ 0 q.1 + markReach (R q.2.1) (M q.2.1) q.2.2) hq)

end Chart

end

end Anderson3D.DiffuEx
