import Anderson3D.SweepAndReset

/-!
# Part A, O1: comparison forms over a whole sweep

Forms `D : (Ω → ℂ) → ℝ` on one fixed port set. `TraceRel S D D'` says that `D'` is the trace of `D`
on the values on `S`. Traces compose and a correction that depends on survivor values only passes
through earlier traces, so the final form of a sweep is the trace of `D₀ + ∑ L_k`.

* `EnergySeq.traceRel_prefix`: this statement for a sweep, with the records `L_k` defined exactly.
* `dual_comparison_of_trace`: the resulting two-sided comparison of the dual forms.
* `exists_split_le`: the entering upper comparison bound `X ≤ C E*` gives `E ≤ C D` (the potential
  seminorm, infimum over lattice functions `v`).
-/

namespace Anderson3D.GapALegalForm

open Anderson3D
open AndersonTools

noncomputable section

section Trace

variable {Ω : Type*}

/-- `D'` is the trace of `D` on `S`. -/
def TraceRel (S : Finset Ω) (D D' : (Ω → ℂ) → ℝ) : Prop :=
  (∀ f g : Ω → ℂ, (∀ i ∈ S, g i = f i) → D' f ≤ D g) ∧
    ∀ f : Ω → ℂ, ∀ η > 0, ∃ g : Ω → ℂ, (∀ i ∈ S, g i = f i) ∧ D g ≤ D' f + η

/-- `D` depends on the values on `S` only. -/
def DepOn (S : Finset Ω) (D : (Ω → ℂ) → ℝ) : Prop :=
  ∀ f g : Ω → ℂ, (∀ i ∈ S, f i = g i) → D f = D g

/-- Trace of a nonnegative form: infimum over the discarded potential coordinates. -/
def trForm (S : Finset Ω) (D : (Ω → ℂ) → ℝ) (f : Ω → ℂ) : ℝ :=
  sInf {y : ℝ | ∃ g : Ω → ℂ, (∀ i ∈ S, g i = f i) ∧ y = D g}

lemma traceRel_trForm (S : Finset Ω) {D : (Ω → ℂ) → ℝ} (hD : ∀ f, 0 ≤ D f) :
    TraceRel S D (trForm S D) := by
  have hne : ∀ f : Ω → ℂ, {y : ℝ | ∃ g : Ω → ℂ, (∀ i ∈ S, g i = f i) ∧ y = D g}.Nonempty :=
    fun f : Ω → ℂ => ⟨D f, f, fun _ _ => rfl, rfl⟩
  refine ⟨fun f g hg => csInf_le ⟨0, ?_⟩ ⟨g, hg, rfl⟩, fun f η hη => ?_⟩
  · rintro _ ⟨g, -, rfl⟩; exact hD g
  · obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne f) (lt_add_of_pos_right _ hη)
    exact ⟨g, hg, hlt.le⟩

lemma trForm_dep (S : Finset Ω) (D : (Ω → ℂ) → ℝ) : DepOn S (trForm S D) := by
  intro f g hfg
  unfold trForm; congr 1; ext y
  exact ⟨fun ⟨h, h1, h2⟩ => ⟨h, fun i hi => (h1 i hi).trans (hfg i hi), h2⟩,
    fun ⟨h, h1, h2⟩ => ⟨h, fun i hi => (h1 i hi).trans (hfg i hi).symm, h2⟩⟩

/-- Traces compose. -/
theorem TraceRel.comp {S S' : Finset Ω} (hSS : S' ⊆ S) {D D' D'' : (Ω → ℂ) → ℝ}
    (h : TraceRel S D D') (h' : TraceRel S' D' D'') : TraceRel S' D D'' := by
  refine ⟨fun f g hg => (h'.1 f g hg).trans (h.1 g g fun _ _ => rfl), fun f η hη => ?_⟩
  obtain ⟨k, hk, hk'⟩ := h'.2 f (η / 2) (by linarith)
  obtain ⟨g, hg, hg'⟩ := h.2 k (η / 2) (by linarith)
  exact ⟨g, fun i hi => (hg i (hSS hi)).trans (hk i hi), by linarith⟩

/-- A survivor correction may be inserted before the trace. -/
theorem TraceRel.add_dep {S : Finset Ω} {D D' M : (Ω → ℂ) → ℝ} (h : TraceRel S D D')
    (hM : DepOn S M) : TraceRel S (fun f => D f + M f) (fun f => D' f + M f) := by
  refine ⟨fun f g hg => ?_, fun f η hη => ?_⟩
  · dsimp only; rw [hM f g fun i hi => (hg i hi).symm]; linarith [h.1 f g hg]
  · obtain ⟨g, hg, hg'⟩ := h.2 f η hη
    exact ⟨g, hg, by dsimp only; rw [hM g f hg]; linarith⟩

/-- Forms of a sweep: alive ports `S k` and comparison form `D k` after `k` steps. -/
structure EnergySeq (Ω : Type*) where
  n : ℕ
  S : ℕ → Finset Ω
  D : ℕ → (Ω → ℂ) → ℝ

namespace EnergySeq

variable (Q : EnergySeq Ω)

/-- Record `L_k = D_{k+1} - Tr_{S_{k+1}} D_k`. For a conversion this is the
same-site and weight correction. -/
def stepRec (k : ℕ) (f : Ω → ℂ) : ℝ := Q.D (k + 1) f - trForm (Q.S (k + 1)) (Q.D k) f

/-- Structural laws: ports are only deleted, every form lives on its alive ports and is `≥ 0`. -/
structure Laws : Prop where
  start : ∀ i, i ∈ Q.S 0
  anti : ∀ k < Q.n, Q.S (k + 1) ⊆ Q.S k
  dep : ∀ k ≤ Q.n, DepOn (Q.S k) (Q.D k)
  nonneg : ∀ k ≤ Q.n, ∀ f, 0 ≤ Q.D k f

/-- **The form at a prefix is the trace of the entering form plus all records**
(corrections go inside the trace). -/
theorem traceRel_prefix (hL : Q.Laws) : ∀ k ≤ Q.n,
    TraceRel (Q.S k) (fun f => Q.D 0 f + ∑ j ∈ Finset.range k, Q.stepRec j f) (Q.D k) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun f g hg => ?_, fun f η hη => ⟨f, fun _ _ => rfl, ?_⟩⟩
    · rw [show g = f from funext fun i => hg i (hL.start i)]; simp
    · simp only [Finset.range_zero, Finset.sum_empty, add_zero]; linarith
  | succ k ih =>
    intro hk
    have hk' : k < Q.n := hk
    have h1 := (ih hk'.le).comp (hL.anti k hk') (traceRel_trForm (Q.S (k + 1)) (hL.nonneg k hk'.le))
    have hdep : DepOn (Q.S (k + 1)) (Q.stepRec k) := fun f g hfg => by
      unfold EnergySeq.stepRec; rw [hL.dep (k + 1) hk f g hfg, trForm_dep _ _ f g hfg]
    have h2 := h1.add_dep hdep
    have e1 : (fun f => trForm (Q.S (k + 1)) (Q.D k) f + Q.stepRec k f) = Q.D (k + 1) := by
      funext f; unfold EnergySeq.stepRec; ring
    rw [e1] at h2
    convert h2 using 2 with f
    rw [Finset.sum_range_succ, add_assoc]

end EnergySeq

end Trace

section Dual

variable {Ω : Type*} [Fintype Ω]

/-- Set of values whose supremum is the dual form. -/
def dualSet (D : (Ω → ℂ) → ℝ) (z : Ω → ℂ) : Set ℝ :=
  {y : ℝ | ∃ f : Ω → ℂ, y = 2 * (Traces.cInner z f).re - D f}

/-- Dual of a trace: for a charge on `S` it is the dual of the original form. -/
theorem TraceRel.dual_eq {S : Finset Ω} {D D' : (Ω → ℂ) → ℝ} (h : TraceRel S D D') {z : Ω → ℂ}
    (hz : ∀ i ∉ S, z i = 0) (hb : BddAbove (dualSet D z)) :
    SweepCommit.dualForm D' z = SweepCommit.dualForm D z := by
  have hin : ∀ f g : Ω → ℂ, (∀ i ∈ S, g i = f i) → Traces.cInner z g = Traces.cInner z f :=
    fun f g hg => Finset.sum_congr rfl fun i _ => by
      by_cases hi : i ∈ S
      · rw [hg i hi]
      · rw [hz i hi, star_zero, zero_mul, zero_mul]
  have hub : ∀ f, 2 * (Traces.cInner z f).re - D' f ≤ SweepCommit.dualForm D z := fun f => by
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨g, hg, hg'⟩ := h.2 f η hη
    have h1 : 2 * (Traces.cInner z g).re - D g ≤ SweepCommit.dualForm D z := le_csSup hb ⟨g, rfl⟩
    rw [hin f g hg] at h1; linarith
  apply le_antisymm
  · refine csSup_le ⟨_, 0, rfl⟩ ?_
    rintro _ ⟨f, rfl⟩; exact hub f
  · refine csSup_le ⟨_, 0, rfl⟩ ?_
    rintro _ ⟨g, rfl⟩
    have h1 : 2 * (Traces.cInner z g).re - D' g ≤ SweepCommit.dualForm D' z :=
      le_csSup ⟨_, by rintro _ ⟨f, rfl⟩; exact hub f⟩ ⟨g, rfl⟩
    linarith [h.1 g g fun _ _ => rfl]

/-- **Two-sided dual comparison** of the trace of `D₀ + Λ` with `D₀` when `|Λ| ≤ ε D₀`. -/
theorem dual_comparison_of_trace {S : Finset Ω} {D₀ Λ D' : (Ω → ℂ) → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (h : TraceRel S (fun f => D₀ f + Λ f) D') (hΛ : ∀ f, |Λ f| ≤ ε * D₀ f)
    (h2 : ∀ (a : ℝ) (f : Ω → ℂ), D₀ ((a : ℂ) • f) = a ^ 2 * D₀ f) {z : Ω → ℂ}
    (hz : ∀ i ∉ S, z i = 0) (hb : BddAbove (dualSet D₀ z)) :
    (1 + ε)⁻¹ * SweepCommit.dualForm D₀ z ≤ SweepCommit.dualForm D' z ∧
      SweepCommit.dualForm D' z ≤ (1 - ε)⁻¹ * SweepCommit.dualForm D₀ z := by
  have hlo : ∀ f, (1 - ε) * D₀ f ≤ D₀ f + Λ f := fun f => by linarith [(abs_le.mp (hΛ f)).1]
  have hhi : ∀ f, D₀ f + Λ f ≤ (1 + ε) * D₀ f := fun f => by linarith [(abs_le.mp (hΛ f)).2]
  have hb' : BddAbove (dualSet (fun f => D₀ f + Λ f) z) := by
    obtain ⟨M, hM⟩ := hb
    have h1 : 0 < 1 - ε := by linarith
    refine ⟨(1 - ε)⁻¹ * M, ?_⟩
    rintro _ ⟨f, rfl⟩
    have h3 : 2 * (Traces.cInner z (((1 - ε : ℝ) : ℂ) • f)).re - D₀ (((1 - ε : ℝ) : ℂ) • f) ≤ M :=
      hM ⟨_, rfl⟩
    rw [Traces.cInner_smul_right, Complex.re_ofReal_mul, h2] at h3
    rw [inv_mul_eq_div, le_div_iff₀ h1]
    have := mul_le_mul_of_nonneg_left (hlo f) h1.le
    nlinarith
  rw [h.dual_eq hz hb']
  exact SweepCommit.dualForm_comparison_of_primal _ D₀ z hε0 hε1 h2 hlo hhi hb

end Dual

/-! ## The potential seminorm on the torus -/

section Split

variable {L : ℕ} [NeZero L]

open TrialUpdates

/-- Lattice Laplacian. -/
def lap (v : Torus3D L → ℂ) (x : Torus3D L) : ℂ :=
  ∑ d : Fin 3, (2 * v x - v (x + torusBasis L d) - v (x - torusBasis L d))

lemma lap_pairing (v u : Torus3D L → ℂ) : Traces.cInner (lap v) u =
    ∑ x : Torus3D L, ∑ d : Fin 3,
      star (v (x + torusBasis L d) - v x) * (u (x + torusBasis L d) - u x) := by
  unfold Traces.cInner lap
  simp only [star_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Torus3D L))]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : ∑ x : Torus3D L, star (v (x + torusBasis L d)) * u (x + torusBasis L d) =
      ∑ x : Torus3D L, star (v x) * u x :=
    Fintype.sum_equiv (Equiv.addRight (torusBasis L d)) _ _ fun x => rfl
  have h2 : ∑ x : Torus3D L, star (v x) * u (x + torusBasis L d) =
      ∑ x : Torus3D L, star (v (x - torusBasis L d)) * u x :=
    Fintype.sum_equiv (Equiv.addRight (torusBasis L d)) _ _ fun x => by simp
  simp only [star_sub, star_mul', star_ofNat, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2]
  have h3 : ∑ x : Torus3D L, 2 * star (v x) * u x = 2 * ∑ x : Torus3D L, star (v x) * u x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h3]; ring

lemma lap_pairing_self (v : Torus3D L → ℂ) :
    (Traces.cInner (lap v) v).re = torusGradNormSq L v := by
  rw [lap_pairing, Complex.re_sum]
  unfold torusGradNormSq
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma grad_nonneg (v : Torus3D L → ℂ) : 0 ≤ torusGradNormSq L v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma lap_pairing_le (v u : Torus3D L → ℂ) :
    (Traces.cInner (lap v) u).re ≤ Real.sqrt (torusGradNormSq L v) * Real.sqrt (torusGradNormSq L u) := by
  rw [lap_pairing]
  unfold torusGradNormSq
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
  rw [norm_mul, norm_star]

lemma sum_lap (v : Torus3D L → ℂ) : ∑ x, lap v x = 0 := by
  have h := lap_pairing v (fun _ => 1)
  simp only [sub_self, mul_zero, Finset.sum_const_zero] at h
  unfold Traces.cInner at h
  simp only [mul_one] at h
  rw [← star_sum] at h
  exact star_eq_zero.mp h

lemma torusDFT_surj (h : Torus3D L → ℂ) : ∃ u : Torus3D L → ℂ, torusDFT L u = h := by
  let F : (Torus3D L → ℂ) →ₗ[ℂ] (Torus3D L → ℂ) :=
    { toFun := torusDFT L
      map_add' := fun a b => by
        funext k; simp only [torusDFT, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c a => by
        funext k
        simp only [torusDFT, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  have hinj : Function.Injective F := by
    refine (injective_iff_map_eq_zero F).mpr fun a ha => ?_
    have h1 := torusDFT_parseval a
    rw [show torusDFT L a = 0 from ha] at h1
    exact (Replay.vecNormSq_eq_zero_iff a).mp (by
      change Traces.vecNormSq a = 0; rw [← h1]; simp [Traces.vecNormSq])
  exact LinearMap.surjective_of_injective hinj h

/-- `Λ⁺(b⁻¹ Δ v) ≤ b⁻² ‖∇v‖²`. -/
lemma invLap_lap_le (v g : Torus3D L → ℂ) {β : ℝ} (hβ : 0 ≤ β) (hg : ∀ x, g x = (β : ℂ) * lap v x) :
    torusInvLap L g ≤ β ^ 2 * torusGradNormSq L v := by
  obtain ⟨u, hu⟩ := torusDFT_surj (L := L) fun k =>
    if k = 0 then 0 else torusDFT L g k / ((torusLapSymbol L k : ℝ) : ℂ)
  have hsum : ∀ f : Torus3D L → ℝ, f 0 = 0 →
      ∑ k ∈ Finset.univ.filter (fun k : Torus3D L => k ≠ 0), f k = ∑ k, f k := fun f h0 => by
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    have : k = 0 := by by_contra h; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [this, h0]
  have hterm : ∀ k : Torus3D L, k ≠ 0 →
      torusLapSymbol L k * ‖torusDFT L u k‖ ^ 2 = ‖torusDFT L g k‖ ^ 2 / torusLapSymbol L k := by
    intro k hk
    rw [hu]; dsimp only
    rw [ite_eq_right hk, norm_div, Complex.norm_real, div_pow, Real.norm_eq_abs, sq_abs]
    by_cases hs : torusLapSymbol L k = 0
    · simp [hs]
    · field_simp
  have hgrad : torusGradNormSq L u = torusInvLap L g := by
    rw [torusGradNormSq_eq_fourier, ← hsum _ (by rw [hu]; simp)]
    exact Finset.sum_congr rfl fun k hk => hterm k (Finset.mem_filter.mp hk).2
  have hpair : (Traces.cInner g u).re = torusInvLap L g := by
    rw [← torusDFT_inner_eq]
    unfold Traces.cInner
    rw [Complex.re_sum, ← hsum _ (by rw [hu]; simp)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 := (Finset.mem_filter.mp hk).2
    rw [hu]; dsimp only
    rw [ite_eq_right hk0, mul_div_assoc', Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_div, Complex.ofReal_re]
  have hgl : (Traces.cInner g u).re = β * (Traces.cInner (lap v) u).re := by
    have : g = (β : ℂ) • lap v := funext fun x => by rw [hg]; rfl
    rw [this, Traces.cInner_smul_left]; simp
  have hle := lap_pairing_le v u
  set a := Real.sqrt (torusGradNormSq L v)
  set c := Real.sqrt (torusGradNormSq L u)
  have ha : a ^ 2 = torusGradNormSq L v := Real.sq_sqrt (grad_nonneg v)
  have hc : c ^ 2 = torusInvLap L g := by rw [← hgrad]; exact Real.sq_sqrt (grad_nonneg u)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have h1 : c ^ 2 ≤ β * (a * c) := by
    rw [hc, ← hpair, hgl]; exact mul_le_mul_of_nonneg_left hle hβ
  have h2 : c ≤ β * a := by
    rcases hc0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have : c * c ≤ (β * a) * c := by nlinarith
      exact le_of_mul_le_mul_right this h0
  rw [← hc, ← ha]
  have := mul_self_le_mul_self hc0 h2
  nlinarith

/-- The minimizing lattice function of the potential seminorm: `b⁻¹ Δ v = 1_A (f - v)`. -/
lemma exists_minimizer {A : Finset (Torus3D L)} (hA : A.Nonempty) {β : ℝ} (hβ : 0 < β)
    (f : Torus3D L → ℂ) : ∃ v : Torus3D L → ℂ,
      ∀ x, (if x ∈ A then f x - v x else 0) = (β : ℂ) * lap v x := by
  let F : (Torus3D L → ℂ) →ₗ[ℂ] (Torus3D L → ℂ) :=
    { toFun := fun v x => (if x ∈ A then v x else 0) + (β : ℂ) * lap v x
      map_add' := fun a b => by
        funext x
        have : lap (a + b) x = lap a x + lap b x := by
          unfold lap; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; ring
        simp only [this, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c a => by
        funext x
        have : lap (c • a) x = c * lap a x := by
          unfold lap; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
        simp only [this, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hinj : Function.Injective F := by
    refine (injective_iff_map_eq_zero F).mpr fun v hv => ?_
    have hv' : ∀ x, (if x ∈ A then v x else 0) + (β : ℂ) * lap v x = 0 := fun x => congrFun hv x
    have h1 : (∑ x ∈ A, ‖v x‖ ^ 2) + β * torusGradNormSq L v = 0 := by
      have h2 : ∑ x, star ((if x ∈ A then v x else 0) + (β : ℂ) * lap v x) * v x = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hv' x]; simp
      have h3 := congrArg Complex.re h2
      simp only [star_add, add_mul, Finset.sum_add_distrib, Complex.add_re, Complex.zero_re] at h3
      have h4 : (∑ x, star ((β : ℂ) * lap v x) * v x).re = β * torusGradNormSq L v := by
        rw [← lap_pairing_self]; unfold Traces.cInner
        rw [← Complex.re_ofReal_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun x _ => ?_
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
      have h5 : (∑ x, star (if x ∈ A then v x else 0) * v x).re = ∑ x ∈ A, ‖v x‖ ^ 2 := by
        rw [Complex.re_sum, ← Finset.sum_subset (Finset.subset_univ A)
          fun x _ hx => by rw [ite_eq_right hx]; simp]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [ite_eq_left hx, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [h4, h5] at h3; exact h3
    have h6 : 0 ≤ ∑ x ∈ A, ‖v x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h7 := mul_nonneg hβ.le (grad_nonneg v)
    have hgrad : torusGradNormSq L v = 0 := by
      have : β * torusGradNormSq L v = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hβ.ne'
    have hvA : ∀ x ∈ A, v x = 0 := fun x hx => by
      have h8 : ∑ x ∈ A, ‖v x‖ ^ 2 = 0 := by linarith
      have h9 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h8 x hx
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h9)
    -- subtract the mean and use the sup bound
    let m : ℂ := (∑ y, v y) / (Fintype.card (Torus3D L) : ℂ)
    let v₀ : Torus3D L → ℂ := fun x => v x - m
    have hcard : (Fintype.card (Torus3D L) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hz : ∑ x, v₀ x = 0 := by
      simp only [v₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m]
      field_simp; ring
    have hg0 : torusGradNormSq L v₀ = 0 := by
      rw [← hgrad]; unfold torusGradNormSq
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by
        simp only [v₀]; congr 2; ring
    have hsup := (torus_meanZero_pairing_and_sup_le v₀ hz).2
    rw [hg0, Real.sqrt_zero, mul_zero] at hsup
    have hconst : ∀ x, v x = m := fun x =>
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hsup x) (norm_nonneg _)))
    obtain ⟨a, ha⟩ := hA
    funext x; rw [hconst x, ← hconst a, hvA a ha]; rfl
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hinj fun x => if x ∈ A then f x else 0
  refine ⟨v, fun x => ?_⟩
  have h : (if x ∈ A then v x else 0) + (β : ℂ) * lap v x = if x ∈ A then f x else 0 := congrFun hv x
  by_cases hx : x ∈ A
  · simp only [hx, ↓reduceIte] at h ⊢; rw [← h]; ring
  · simp only [hx, ↓reduceIte, zero_add] at h ⊢; exact h.symm

/-- **Duality for the potential seminorm**. If `X ≤ C E_b*` on neutral
charges, then `E_b ≤ C D`: every `f` has a splitting `f = α + v` with
`‖α‖² + b⁻¹ ‖∇v‖² ≤ C D(f)`. -/
theorem exists_split_le {A : Finset (Torus3D L)} (hA : A.Nonempty) {b C : ℝ} (hb : 0 < b) (hC : 0 < C)
    (D : ({i // i ∈ A} → ℂ) → ℝ)
    (h2 : ∀ (a : ℝ) (f : {i // i ∈ A} → ℂ), D ((a : ℂ) • f) = a ^ 2 * D f)
    (hbdd : ∀ z : {i // i ∈ A} → ℂ, ∑ i, z i = 0 → BddAbove (dualSet D z))
    (hup : ∀ z : {i // i ∈ A} → ℂ, ∑ i, z i = 0 → SweepCommit.dualForm D z ≤
      C * (Traces.vecNormSq z + b * torusInvLap L fun x => if hx : x ∈ A then z ⟨x, hx⟩ else 0))
    (f : {i // i ∈ A} → ℂ) : ∃ v : Torus3D L → ℂ,
      (∑ i, ‖f i - v i.1‖ ^ 2) + b⁻¹ * torusGradNormSq L v ≤ C * D f := by
  obtain ⟨v, hv⟩ := exists_minimizer hA (inv_pos.mpr hb) fun x => if hx : x ∈ A then f ⟨x, hx⟩ else 0
  refine ⟨v, ?_⟩
  let α : {i // i ∈ A} → ℂ := fun i => f i - v i.1
  let g : Torus3D L → ℂ := fun x => if hx : x ∈ A then α ⟨x, hx⟩ else 0
  have hg : ∀ x, g x = ((b⁻¹ : ℝ) : ℂ) * lap v x := fun x => by
    rw [← hv x]; by_cases hx : x ∈ A <;> simp [g, α, hx]
  have hsumA : ∀ h : Torus3D L → ℂ, (∀ x ∉ A, h x = 0) → ∑ i : {i // i ∈ A}, h i.1 = ∑ x, h x :=
    fun h h0 => (Finset.sum_coe_sort A h).trans
      (Finset.sum_subset (Finset.subset_univ A) fun x _ hx => h0 x hx)
  have hgα : ∀ i : {i // i ∈ A}, g i.1 = α i := fun i => by simp [g, i.2]
  have hneut : ∑ i, α i = 0 := by
    have h1 := hsumA g fun x hx => by simp [g, hx]
    simp only [hgα] at h1
    rw [h1, Finset.sum_congr rfl fun x _ => hg x, ← Finset.mul_sum, sum_lap, mul_zero]
  have hαv : (∑ i : {i // i ∈ A}, star (α i) * v i.1).re = b⁻¹ * torusGradNormSq L v := by
    have h1 := hsumA (fun x => star (g x) * v x) fun x hx => by simp [g, hx]
    simp only [hgα] at h1
    rw [h1, ← lap_pairing_self]; unfold Traces.cInner
    rw [← Complex.re_ofReal_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    rw [hg, star_mul', Complex.star_def, Complex.conj_ofReal]; ring
  set E := (∑ i, ‖f i - v i.1‖ ^ 2) + b⁻¹ * torusGradNormSq L v with hE
  have hαf : (Traces.cInner α f).re = E := by
    have h1 : Traces.cInner α f = Traces.cInner α α + ∑ i : {i // i ∈ A}, star (α i) * v i.1 := by
      unfold Traces.cInner; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [α]; ring
    rw [h1, Complex.add_re, Traces.cInner_self_re, hαv]; rfl
  have hstar : SweepCommit.dualForm D α ≤ C * E := by
    refine (hup α hneut).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have h1 := invLap_lap_le v g (inv_pos.mpr hb).le hg
    have h2 : b * torusInvLap L g ≤ b⁻¹ * torusGradNormSq L v := by
      calc b * torusInvLap L g ≤ b * (b⁻¹ ^ 2 * torusGradNormSq L v) :=
            mul_le_mul_of_nonneg_left h1 hb.le
        _ = _ := by field_simp
    exact add_le_add (le_of_eq rfl) h2
  have h3 : 2 * (Traces.cInner α ((C : ℂ) • f)).re - D ((C : ℂ) • f) ≤ C * E :=
    (le_csSup (hbdd α hneut) ⟨_, rfl⟩).trans hstar
  rw [Traces.cInner_smul_right, Complex.re_ofReal_mul, hαf, h2] at h3
  have h4 : C * E ≤ C * (C * D f) := by nlinarith
  exact le_of_mul_le_mul_left h4 hC

end Split

end

end Anderson3D.GapALegalForm
