import Anderson3D.PrefixLimResetKind
import Anderson3D.DiffuLocRun

/-!
# The local environments converge along one filter

The statements of `PrefixLimReset` allow a countable exceptional set of factors. This set may depend on the energy at which the marks are
read, and the energy runs over an uncountable set. Here is the version without exceptions, for one filter `l`: if the
records at the positions of a cube converge and their discrete fields are eventually constant, then the local marks converge at this
energy. It is the version above for a family which does not depend on the factor. So excluded factors can come from the
records only, which are read at representative energies.

* `tendsto_locMark` : the marks of one state;
* `tendsto_env` : a continuous function of finitely many coordinates of `locEnv`, if the marks converge;
* **`tendsto_mark_run`** : along a sequence of horizons, at an energy which is good for all of them, and with a radius and a depth for
  which `StageTame` holds, the local marks of the stored run converge, if the stored records which they read converge.  The sign of the
  report is needed off the auxiliary sites only.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Metric
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.PrefixTree Anderson3D.GapLoc Anderson3D.GapA.Sched
open Anderson3D.Operator Anderson3D.Diffu Anderson3D.DiffuEx

noncomputable section

section Plain

variable {X S Y : Type*} {l : Filter X}

/-- One filter as a family which does not depend on the factor. -/
lemma stableOn_plain {d : X → S} (h : ∃ s, ∀ᶠ x in l, d x = s) : StableOn (fun _ => l) univ fun _ => d :=
  ⟨∅, countable_empty, fun _ _ _ => h⟩

lemma tameOn_plain [TopologicalSpace Y] {F : X → Y} (h : ∃ y, Tendsto F l (𝓝 y)) : TameOn (fun _ => l) univ fun _ => F :=
  let ⟨y, hy⟩ := h; ⟨∅, {y}, countable_empty, countable_singleton y, fun _ _ _ => ⟨y, rfl, hy⟩⟩

/-- A family which does not depend on the factor has no exceptions. -/
lemma plain_of_tameOn [TopologicalSpace Y] {F : X → Y} (h : TameOn (fun _ => l) univ fun _ => F) : ∃ y, Tendsto F l (𝓝 y) := by
  obtain ⟨B, D, hB, -, h⟩ := h
  obtain ⟨κ, hκ⟩ : ∃ κ, κ ∉ B := by
    by_contra h'
    push Not at h'
    exact Set.not_countable_univ (hB.mono fun x _ => h' x)
  obtain ⟨y, -, hy⟩ := h κ (mem_univ κ) hκ
  exact ⟨y, hy⟩

end Plain

section Marks

variable {X : Type*} {l : Filter X} [NeBot l] {L : X → ℕ} [∀ x, NeZero (L x)] {st : ∀ x, GlobalStageState (L x)}
  {o : ∀ x, Torus3D (L x)} {t : X → Site3D} {z₀ : Site3D} {N : ℕ}

/-- **The local marks converge**, without exceptional factors. -/
theorem tendsto_locMark {R M : ℕ} (hL : Tendsto L l atTop)
    (hk : ∀ v, dZ z₀ v ≤ N + 1 → ∃ s, ∀ᶠ x in l, ((st x).site (coordChart (o x) (t x) v)).kind = s)
    (ha : ∀ v, dZ z₀ v ≤ N → ∃ y, Tendsto (fun x => ((st x).site (coordChart (o x) (t x) v)).a) l (𝓝 y))
    (hℓ : ∀ v, dZ z₀ v ≤ N → ∃ y, Tendsto (fun x => ((st x).site (coordChart (o x) (t x) v)).ℓ) l (𝓝 y))
    (hr : ∀ v, dZ z₀ v ≤ N → ∃ y, Tendsto (fun x => ((st x).site (coordChart (o x) (t x) v)).rStored) l (𝓝 y))
    (ht : ∃ y, Tendsto (fun x => (st x).t) l (𝓝 y)) (hE : ∃ y, Tendsto (fun x => (st x).E) l (𝓝 y))
    (hpos : ∃ c > 0, ∀ᶠ x in l, ∀ v, dZ z₀ v ≤ N → ((st x).site (coordChart (o x) (t x) v)).kind = .auxiliary →
      c ≤ ((st x).site (coordChart (o x) (t x) v)).ℓ) {v : Site3D}
    (hb : LevelBall (fun _ => l) univ (fun _ => st) (fun _ => o) (fun _ => t) v R (M + 1))
    (hsgn : ∃ s, ∀ᶠ x in l, decide (((st x).site (coordChart (o x) (t x) v)).kind ≠ .auxiliary ∧
      0 < ((st x).site (coordChart (o x) (t x) v)).a) = s) (m : MarkIx)
    (hv : dZ z₀ v + (M + 1) * R ≤ N) (hm : ∀ w, m = .inr w → dZ z₀ v + dZ 0 w ≤ N) :
    ∃ y, Tendsto (fun x => locMark (st x) R M (coordChart (o x) (t x) v) m) l (𝓝 y) := by
  have hL' : ∀ κ ∈ (univ : Set ℝ), Tendsto ((fun _ => L : ℝ → X → ℕ) κ) ((fun _ => l : ℝ → Filter X) κ) atTop := fun _ _ => hL
  have hk' : ∀ v, dZ z₀ v ≤ N + 1 → StableOn (fun _ => l) univ fun (_ : ℝ) x => ((st x).site (coordChart (o x) (t x) v)).kind :=
    fun v hv => stableOn_plain (hk v hv)
  have h : TameWin (fun _ => l) univ (fun _ => st) (fun _ => o) (fun _ => t) z₀ N R :=
    { side := fun _ _ => hL.eventually_ge_atTop _
      kind := fun v hv => hk' v (by omega)
      a := fun v hv => tameOn_plain (ha v hv)
      ell := fun v hv => tameOn_plain (hℓ v hv)
      ell_pos := fun _ _ => hpos
      rS := fun v hv => tameOn_plain (hr v hv)
      t := tameOn_plain ht
      E := tameOn_plain hE
      trim := fun v hv w hw => trim_of_kind hL' hk' hv hw }
  exact plain_of_tameOn (h.locMark hL' hb (stableOn_plain hsgn) m hv hm)

end Marks

section Env

variable {C : ℝ} {b : ℕ → Site3D → ℝ}

/-- Clamping is continuous. -/
lemma tendsto_clamp {X : Type*} {l : Filter X} {r : ℝ} (hr : 0 ≤ r) {z : X → ℂ} {y : ℂ} (h : Tendsto z l (𝓝 y)) :
    Tendsto (fun x => (EnvSp.clamp hr (z x) : ℂ)) l (𝓝 (EnvSp.clamp hr y : ℂ)) := by
  by_cases hy : ‖y‖ ≤ r
  · have e : (EnvSp.clamp hr y : ℂ) = y := ite_eq_left hy
    rw [e, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun x => 2 * ‖z x - y‖) l (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 h).const_mul 2
    exact squeeze_zero (fun _ => norm_nonneg _) (fun x => EnvSp.clamp_near hr hy) h1
  · have h0 : ‖y‖ ≠ 0 := (hr.trans_lt (not_le.1 hy)).ne'
    have e : (EnvSp.clamp hr y : ℂ) = ((r / ‖y‖ : ℝ) : ℂ) * y := ite_eq_right hy
    rw [e]
    refine Tendsto.congr' ?_ (((Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.div h.norm h0)).mul h)
    filter_upwards [h.norm.eventually_const_lt (not_le.1 hy)] with x hx
    exact (ite_eq_right (not_le.2 hx)).symm

/-- **A continuous function of finitely many coordinates of the local environment converges**, if the marks do. -/
theorem tendsto_env {X : Type*} {l : Filter X} {L : X → ℕ} [∀ x, NeZero (L x)] {S : ∀ x, ℕ → GlobalStageState (L x)}
    {p : ∀ x, Torus3D (L x)} {R M : ℕ → ℕ} (G : C(EnvSp C b, ℝ)) (I : Finset (Site3D × ℕ × MarkIx))
    (h : ∀ q ∈ I, ∃ y, Tendsto (fun x => locMark (S x q.2.1) (R q.2.1) (M q.2.1) (p x + projTorus (L x) q.1) q.2.2) l (𝓝 y)) :
    ∃ y, Tendsto (fun x => G (EnvSp.keep I (locEnv C b (S x) R M (p x)))) l (𝓝 y) := by
  choose! y hy using h
  let y' : EnvSp C b := fun q => EnvSp.clamp (markRad_nonneg C b q.2.1 q.2.2) (y q)
  refine ⟨G (EnvSp.keep I y'), Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hG⟩ := EnvSp.exists_unif G I (half_pos hε)
  have h1 : ∀ᶠ x in l, ∀ q ∈ I, ‖(locEnv C b (S x) R M (p x) q : ℂ) - y' q‖ ≤ δ := (Finset.eventually_all I).2 fun q hq =>
    ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_clamp (markRad_nonneg C b q.2.1 q.2.2) (hy q hq))).eventually_lt_const hδ).mono
      fun x hx => hx.le
  filter_upwards [h1] with x hx
  rw [Real.dist_eq]
  exact (hG _ _ hx).trans_lt (half_lt_self hε)

end Env

section Run

open Anderson3D.VarStep Anderson3D.BdryRun

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ}

/-- **The local marks of the stored run converge** if the stored records which they read converge. -/
theorem tendsto_mark_run (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M) (hβ : β < 1) {E : ℝ} (hE : ∀ n, E ∈ goodE S n)
    (w : ∀ n, (S.z n).Om) {j R Q : ℕ} (hT : StageTame S j R Q) (z : Site3D) (i : MarkIx)
    (hk : ∀ v, dZ z v ≤ markReach R Q i → ∃ s, ∀ᶠ n in atTop, (stRecs S n (w n) j E (coordChart 0 0 v)).site.kind = s)
    (hs : ∀ v, dZ z v ≤ markReach R Q i → ∃ s, ∀ᶠ n in atTop, decide ((stRecs S n (w n) j E (coordChart 0 0 v)).site.kind ≠ .auxiliary ∧
      0 < (stRecs S n (w n) j E (coordChart 0 0 v)).site.a) = s)
    (ha' : ∀ v, dZ z v ≤ markReach R Q i → ∃ y, Tendsto (fun n => (stRecs S n (w n) j E (coordChart 0 0 v)).site.a) atTop (𝓝 y))
    (hℓ : ∀ v, dZ z v ≤ markReach R Q i → ∃ y, Tendsto (fun n => (stRecs S n (w n) j E (coordChart 0 0 v)).site.ℓ) atTop (𝓝 y))
    (hr : ∀ v, dZ z v ≤ markReach R Q i → ∃ y, Tendsto (fun n => (stRecs S n (w n) j E (coordChart 0 0 v)).site.rStored) atTop (𝓝 y)) :
    ∃ y : ℂ, Tendsto (fun n => locMark (recEnv ((S.z n).H.clock j) E (stRecs S n (w n) j E)) R Q (coordChart 0 0 z) i) atTop (𝓝 y) := by
  obtain ⟨hR, c, hc, bm, hT⟩ := hT
  have hL : Tendsto (fun n => (S.z n).H.L) atTop atTop :=
    tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono (fun n => mul_le_of_le_one_right (Nat.cast_nonneg _)
      (pow_le_one₀ ((S.z n).H.clock_pos _).le ((S.z n).H.clock_le_one _))) S.side_big)
  obtain ⟨N₀, h1, h2, h3⟩ : ∃ N₀, (Q + 1) * R ≤ N₀ ∧ N₀ + 1 ≤ markReach R Q i ∧ ∀ u, i = .inr u → dZ 0 u ≤ N₀ := by
    have h4 : (Q + 2) * R = (Q + 1) * R + R := by ring
    rcases i with i | u
    · exact ⟨(Q + 1) * R, le_rfl, by change _ ≤ (Q + 2) * R; omega, fun u h => by cases h⟩
    · refine ⟨max ((Q + 1) * R) (dZ 0 u), le_max_left _ _, ?_, fun u' h => by cases h; exact le_max_right _ _⟩
      change _ ≤ (Q + 2) * R + dZ 0 u
      omega
  have hz : dZ z z = 0 := dZ_self z
  refine tendsto_locMark (l := atTop) (L := fun n => (S.z n).H.L) (st := fun n => recEnv ((S.z n).H.clock j) E (stRecs S n (w n) j E))
    (o := fun _ => 0) (t := fun _ => 0) (z₀ := z) (N := N₀) hL (fun v hv => hk v (hv.trans h2)) (fun v hv => ha' v (by omega))
    (fun v hv => hℓ v (by omega)) (fun v hv => hr v (by omega)) ⟨_, S.clock_lim hβ j⟩ ⟨E, tendsto_const_nhds⟩
    ⟨1 / 4, by norm_num, ?_⟩ (v := z) (fun _ _ => ⟨c, hc, ?_⟩) (hs z (by omega)) i (by omega) (fun u hu => by have := h3 u hu; omega)
  · filter_upwards [hT] with n h4 v _ hv
    exact (h4.2 (w n) E (hE n) _ rfl).2.1 _ (GapLoc.mem_active_iff.2 (by rw [hv]; exact fun h => by cases h))
  · filter_upwards [hT, hL.eventually_gt_atTop (4 * (Nat.ceil (2 * bm) + 2) + 2)] with n h4 h5
    obtain ⟨g1, -, g3⟩ := h4.2 (w n) E (hE n) _ rfl
    exact ⟨bm, h5, g1, fun k hk' u _ hu => g3 k (Nat.lt_succ_iff.1 hk') _ hu⟩

end Run

end

end Anderson3D.PrefixLim
