import Anderson3D.MomAvgSum
import Anderson3D.MomThmADef
import Anderson3D.MsdGood
import Anderson3D.DensStepIn

/-!
# Theorem B from Theorem A for the finished run

* `final_endPt`: the final state of a good sample as an `EndPt`.
* `run_horD`: one horizon of the finished run as `HorD`; Theorem A is a hypothesis.
* `long_horizon`: the conditions "horizon long compared with `σ`", `t_{j₀} ^ (10 ^ (-4)) < λ`, and "scale of the weight at most `L`"
  hold as soon as `log (1 / t_m)` is above a bound which depends on `σ`.
* `length_le_side`: `(α t₀ t_n) ^ (-1/2) ≤ L`, in the same way.
* `exists_horizons_step`: horizons with consecutive numbers of stages, so that the final clocks have bounded ratios.
* **`resolventFourth_of_theoremA`**: `TheoremA R` implies `ResolventFourth σ c d` for all small `σ` and all `[c, d]` inside the band.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.MomRun

open scoped BigOperators
open Finset Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.GapC Anderson3D.Msd
open AndersonTools Anderson3D.TraceBridge
open Anderson3D.Multiscale
open Anderson3D.Multiscale.MasterRepair (coreOfRun)
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.Stage0Discharge
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

/-! ### Clocks -/

lemma clock_eq_exp (z : Hz k) : z.H.clock z.H.m = Real.exp (-Sz z) := by
  change _ = Real.exp (-Real.log (1 / z.H.clock z.H.m))
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log (z.H.clock_pos _)]

lemma clock_rpow (z : Hz k) (e : ℝ) : (z.H.clock z.H.m) ^ e = Real.exp (-(e * Sz z)) := by
  rw [clock_eq_exp, ← Real.exp_mul]; congr 1; ring

/-- The parameters of a horizon depend on `σ` only. -/
lemma P_eq (z : Hz k) {σ : ℝ} (h : z.σ = σ) (h0 : 0 < σ) (h1 : σ < min k.σ_exec (stage0SigmaThresh a b)) :
    z.P = bandP ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) k.σ_exec σ h0 h1 := by
  subst h; rfl

lemma sigma_le_lam (z : Hz k) : z.σ ≤ z.H.lam := Real.le_sqrt_of_sq_le (sigma_sq_le_lambdaSq z)

/-- **The two conditions on long horizons.** The bound for `Sz z` depends on `σ` only. -/
theorem long_horizon {σ : ℝ} (hσ : 0 < σ) : ∃ S₀ : ℝ, ∀ z : Hz k, z.σ = σ → S₀ ≤ Sz z → ∀ j₀, IsStart z j₀ →
    (z.H.clock j₀) ^ ((1 : ℝ) / 10 ^ 4) < z.H.lam ∧ Rm z ≤ z.H.L := by
  refine ⟨max 0 (10 ^ 6 * (1 - Real.log σ)), fun z hz hS j₀ hj => ?_⟩
  have h0 : 0 ≤ Sz z := (le_max_left _ _).trans hS
  have h1 := (le_max_right _ _).trans hS
  constructor
  · refine lt_of_lt_of_le ?_ (hz.ge.trans (sigma_le_lam z))
    have h2 := clock_late hj.2.1 le_rfl
    refine (Real.rpow_le_rpow (z.H.clock_pos j₀).le h2 (by positivity)).trans_lt ?_
    rw [clock_rpow, ← Real.exp_mul, ← Real.lt_log_iff_exp_lt hσ]
    norm_num at h1 ⊢; linarith
  · refine le_trans ?_ z.H.hL_ge_tm20
    change (z.H.clock z.H.m) ^ (-(2 / 10 ^ 20) : ℝ) ≤ (z.H.clock z.H.m) ^ (-20 : ℝ)
    exact Real.rpow_le_rpow_of_exponent_ge (z.H.clock_pos _) (z.H.clock_le_one _) (by norm_num)

/-- **The diffusive length is below the side of the torus**: `(α t₀ t_n) ^ (-1/2) ≤ L` at every stage `n ≤ m`, for a constant `α` fixed before the
horizon. The bound for `Sz z` depends on `σ` and `α` only. -/
theorem length_le_side {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) : ∃ S₀ : ℝ, ∀ z : Hz k, z.σ = σ → S₀ ≤ Sz z → ∀ n ≤ z.H.m,
    (α * z.H.clock 0 * z.H.clock n) ^ (-(1 / 2) : ℝ) ≤ z.H.L := by
  refine ⟨max 0 (-Real.log (α * σ ^ 2)), fun z hz hS n hn => ?_⟩
  have h0 : 0 ≤ Sz z := (le_max_left _ _).trans hS
  have h1 := (le_max_right _ _).trans hS
  have hb0 : 0 < α * σ ^ 2 := by positivity
  have h2 : σ ^ 2 ≤ z.H.clock 0 := by
    have h3 : σ ^ 2 ≤ Replay.lambdaSq z.P.σ z.P.q z.H.m := (congrArg (· ^ 2) hz).ge.trans (sigma_sq_le_lambdaSq z)
    unfold HorizonConfig.clock Replay.clockM
    rw [pow_zero, mul_one]; exact h3
  have h4 : Real.exp (-(2 * Sz z)) ≤ α * z.H.clock 0 * z.H.clock n := by
    have h5 : Real.exp (-Sz z) ≤ α * σ ^ 2 := by
      rw [← Real.exp_log hb0]; exact Real.exp_le_exp.2 (by linarith)
    have h6 : Real.exp (-Sz z) ≤ z.H.clock n := by
      rw [← clock_eq_exp, clock_eq_clock0_mul_pow z.P z.H z.H.m, clock_eq_clock0_mul_pow z.P z.H n]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one z.P.hq0.le z.P.hq_lt1.le hn) (z.H.clock_pos 0).le
    rw [show -(2 * Sz z) = -Sz z + -Sz z by ring, Real.exp_add]
    exact mul_le_mul (h5.trans (mul_le_mul_of_nonneg_left h2 hα.le)) h6 (Real.exp_pos _).le (mul_nonneg hα.le (z.H.clock_pos 0).le)
  refine (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h4 (by norm_num)).trans (le_trans ?_ z.H.hL_ge_tm20)
  change _ ≤ (z.H.clock z.H.m) ^ (-20 : ℝ)
  rw [clock_rpow, ← Real.exp_mul]
  exact Real.exp_le_exp.2 (by linarith)

/-! ### The final state -/

lemma stR_final (R : Rows k) (z : Hz k) (E : ℝ) (ω : z.Om) :
    stR R z E z.H.m ω = repairedFinalState z.P z.H z.S0 (R.inp z) ω E := by
  have e : ∀ n (hn : n ≤ z.H.m), n = z.H.m → (runR R z ω n hn).state E = repairedFinalState z.P z.H z.S0 (R.inp z) ω E := by
    intro n hn h
    subst h
    have h1 := fin3_eq (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z)
      (R.hDag z).mid ω z.H.m le_rfl
    exact (congrArg (fun A => A.state E) h1).symm
  exact e _ _ (min_self _)

open Classical in
/-- Damping of the final state. -/
def wEnd {L : ℕ} [NeZero L] (st : GlobalStageState L) (i : Torus3D L) : ℂ := if i ∈ st.activeSet then (st.site i).rExact else 0

theorem final_endPt (R : Rows k) (z : Hz k) (ω : z.Om) {E c C : ℝ} (hE : E ∈ Set.Ioo z.P.u z.P.v)
    (hnc : E ∉ (repairedFinalCuts z.P z.H z.S0 (R.inp z) ω : Set ℝ))
    (hp : (repairedFinalState z.P z.H z.S0 (R.inp z) ω E).pendingSet = ∅) {T : Torus3D z.H.L → Prop}
    (hT : ∀ i ∈ (repairedFinalState z.P z.H z.S0 (R.inp z) ω E).terminalSet, T i)
    (hdet : E ∉ badE (torusHam3DOf z.H.L z.σ (fullOmegaTrueSign ω)) (offM T) (z.H.clock z.H.m))
    (hc : c ≤ z.P.c_r) (hC0 : 0 ≤ C) (hC1 : z.P.C_r ≤ C) (hC2 : entC z.P ≤ C) :
    EndPt (torusHam3DOf z.H.L z.σ (fullOmegaTrueSign ω)) (offM T) (repairedFinalState z.P z.H z.S0 (R.inp z) ω E).activeSet
      (z.H.clock z.H.m) E c C (wEnd (repairedFinalState z.P z.H z.S0 (R.inp z) ω E))
      (repairedFinalState z.P z.H z.S0 (R.inp z) ω E).fullRes := by
  obtain ⟨hs, hleg⟩ := repairedFinal_legal z.P z.H z.S0 (R.inp z) ω hE hnc
  have hev := repairedFinal_evalE z.P z.H z.S0 (R.inp z) ω hE hnc
  obtain ⟨-, -, -, -, e5, e6, -⟩ := legal_endpoint_implies_realize z.P z.H _ _ hleg hs hp
  set st := repairedFinalState z.P z.H z.S0 (R.inp z) ω E with hst
  have ed : (Matrix.diagonal fun j => if j ∈ st.activeSet then (z.H.clock z.H.m : ℂ) * (st.site j).rExact else 0) =
      Matrix.diagonal fun i => (z.H.clock z.H.m : ℂ) * wEnd st i := by
    congr 1; funext i; unfold wEnd; split_ifs <;> simp
  rw [hev] at e5 e6
  exact
    { herm := ham_herm _
      symm := ham_symm _
      inv1 := by rw [← ed]; exact e5
      inv2 := by rw [← ed]; exact e6
      sub := fun i hi => by
        by_contra h
        refine mem_offM.1 hi (hT i ?_)
        rw [st.terminalSet_eq_compl_activeSet]; exact mem_compl.2 h
      w_off := fun i hi => ite_eq_right hi
      w_norm := fun i => by
        unfold wEnd; split_ifs with h
        · exact (hleg.r_bounds i h).2.2.trans hC1
        · rwa [norm_zero]
      w_im := fun i hi => by
        rw [wEnd, ite_eq_left hi]; exact hc.trans (hleg.r_bounds i hi).1
      ent := fun i hi j hj => (legal_ent_le hleg hi hj).trans hC2
      det := hdet }

/-! ### Sums over a product, in terms of one sample space -/

section Reindex

variable {A B Om : Type*} [Fintype A] [Fintype B] [Fintype Om] (e : A × B ≃ Om) {w : A → B → ℝ} {f : Om → ℝ}

lemma of_mem_filter {p : A → Prop} {inst : DecidablePred p} {s : Finset A} {x : A} (h : x ∈ @filter _ p inst s) : p x :=
  (mem_filter.1 h).2

lemma re_sum (h : ∀ x y, w x y = f (e (x, y))) (g : Om → ℝ) : ∑ x, ∑ y, w x y * g (e (x, y)) = ∑ ω, f ω * g ω := by
  simp only [h]
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp e fun ω => f ω * g ω

omit [Fintype A] [Fintype B] [Fintype Om] in
lemma re_filter {_iA : Fintype A} {_iB : Fintype B} {_iO : Fintype Om} (h : ∀ x y, w x y = f (e (x, y))) (g F : Om → ℝ)
    (hF : ∀ ω, f ω * g ω = F ω) (p : Om → Prop) {_iD : DecidablePred fun x : A × B => p (e x)} {_iE : DecidablePred p} :
    ∑ x ∈ univ.filter (fun x : A × B => p (e x)), w x.1 x.2 * g (e x) = ∑ ω ∈ univ.filter p, F ω := by
  rw [sum_filter, sum_filter, ← Equiv.sum_comp e]
  refine sum_congr rfl fun x _ => ?_
  rw [h, hF]

lemma re_event (h : ∀ x y, w x y = f (e (x, y))) (S : Finset Om) {i1 : ∀ x y, Decidable (e (x, y) ∈ S)} :
    ∑ x, ∑ y, w x y * (@ite ℝ (e (x, y) ∈ S) (i1 x y) 1 0) = ∑ ω ∈ S, f ω := by
  classical
  have h1 := re_sum e h fun ω => if ω ∈ S then 1 else 0
  refine (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_).trans (h1.trans ?_)
  · split_ifs <;> rfl
  · simp

lemma re_event' (h : ∀ x y, w x y = f (e (x, y))) (S : Finset Om) {i1 : ∀ x y, Decidable (e (x, y) ∉ S)} :
    ∑ x, ∑ y, w x y * (@ite ℝ (e (x, y) ∉ S) (i1 x y) 0 1) = ∑ ω ∈ S, f ω := by
  classical
  refine Eq.trans (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_) (re_event e h S (i1 := fun _ _ => inferInstance))
  by_cases h1 : e (x, y) ∈ S <;> simp [h1]

end Reindex

/-! ### One horizon -/

section Horizon

variable (R : Rows k) (z : Hz k)

/-- The core of the run. -/
abbrev cr : MasterRepair.ReplayCore z.P z.H := coreOfRun (R.inp z) (R.geo z)

/-- Seeds. -/
abbrev Sd : Type := AuxSpace z.H.L z.H.m (R.inp z).PrivCoord (R.inp z).PrivVal

/-- Weights of the seeds. -/
abbrev wS : Sd R z → ℝ := auxWeight z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m (R.inp z).P_priv

lemma prob_smp (η : Torus3D z.H.L → Bool) (y : Sd R z) :
    (torusProductSpace z.H.L).prob η * wS R z y = (fullP (cr R z)).prob (R.smp z η y) :=
  fullReverseCoupling_preserves_prob z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m (R.inp z).P_priv η y

/-- The coupling. -/
abbrev eS : (Torus3D z.H.L → Bool) × Sd R z ≃ z.Om :=
  fullReverseCouplingEquiv z.H.L z.H.m (R.inp z).PrivCoord (R.inp z).PrivVal

end Horizon

set_option maxHeartbeats 1000000 in
open Classical in
/-- **One horizon of the finished run.** `F` is the exceptional set of Theorem A. -/
theorem run_horD (R : Rows k) (z : Hz k) {c C c₁ c₂ δ K₀ e CA Cp Cg cη η : ℝ} {j₀ b' : ℕ}
    (hb' : 2 ≤ b') (hcomp : CompBounds (cr R z) b' Cp cη η)
    (hmom : ∀ x, Ex (fullP (cr R z)) (fun ω => ((comp (torusGeo z.H.L) (Tmask (cr R z) ω) x).card : ℝ) ^ 612) ≤ 1 + 2 * 27 ^ 612)
    (hprob : (fullP (cr R z)).eventProb (badEv (cr R z) j₀ ⌈(z.H.clock z.H.m) ^ (-(1 / 12) : ℝ)⌉₊) ≤ Cg * (z.H.clock z.H.m) ^ (9000 : ℝ))
    (hgood : ∀ ω ∉ badEv (cr R z) j₀ ⌈(z.H.clock z.H.m) ^ (-(1 / 12) : ℝ)⌉₊,
      (∀ x, compRad (torusGeo z.H.L) (Tmask (cr R z) ω) x < ⌈(z.H.clock z.H.m) ^ (-(1 / 12) : ℝ)⌉₊) ∧
      ∀ E ∈ Set.Ioo z.P.u z.P.v, E ∉ (repairedFinalCuts z.P z.H z.S0 (R.inp z) ω : Set ℝ) →
        (repairedFinalState z.P z.H z.S0 (R.inp z) ω E).pendingSet = ∅ ∧
        ∀ i ∈ (repairedFinalState z.P z.H z.S0 (R.inp z) ω E).terminalSet, Tmask (cr R z) ω i)
    {F : Set ℝ} (hF : F.Finite)
    (hA : ∀ E ∈ Set.Ioo z.P.u z.P.v, E ∉ F → ∀ p : ℕ, Even p → 4 ≤ p → (p : ℝ) ≤ K₀ * Sz z ^ (1 - 1 / e) →
      ∑ ω ∈ univ.filter (fun ω => ω ∉ badEv (cr R z) j₀ ⌈(z.H.clock z.H.m) ^ (-(1 / 12) : ℝ)⌉₊),
        pr z ω * endMom (stR R z E z.H.m ω).activeSet (z.H.clock z.H.m) (stR R z E z.H.m ω).fullRes (dT z.H.L) p ≤
          (CA * p) ^ (CA * p) * Fintype.card (Torus3D z.H.L))
    (hc : c ≤ z.P.c_r) (hC0 : 0 ≤ C) (hC1 : z.P.C_r ≤ C) (hC2 : entC z.P ≤ C)
    (hu : z.P.u ≤ c₁ - δ) (hv : c₂ + δ ≤ z.P.v) (hCp : 0 ≤ Cp) (hCg : 0 ≤ Cg)
    (hS : 200 ≤ Sz z) (hsm : 4 * C ^ 2 * (126 * 343) * Real.exp (-(Sz z / 4)) ≤ 1) :
    HorD z.σ (torusProductSpace z.H.L).prob (wS R z) (fun ω => R.smp z ω.1 ω.2 ∉ badEv (cr R z) j₀ ⌈(z.H.clock z.H.m) ^ (-(1 / 12) : ℝ)⌉₊)
      (fun ω => Tmask (cr R z) (R.smp z ω.1 ω.2)) (z.H.clock z.H.m) (Sz z) c C (126 ^ 612 * (1 + 125 * (1 + 2 * 27 ^ 612))) δ c₁ c₂ K₀ e CA
      (Cp + Cg) cη η 2 ⌈(z.H.clock z.H.m) ^ (-(1 / 12) : ℝ)⌉₊ (fun Z y x => y.1 ∈ flipBad (cr R z) x Z)
      (fun Z η' y x => R.smp z η' y ∈ numBad (cr R z) x Z) := by
  set r₀ : ℕ := ⌈(z.H.clock z.H.m) ^ (-(1 / 12) : ℝ)⌉₊ with hr₀
  have ht0 := z.H.clock_pos z.H.m
  have hr1 : (r₀ : ℝ) ≤ 2 * Real.exp (Sz z / 12) := by
    have h1 : (r₀ : ℝ) < (z.H.clock z.H.m) ^ (-(1 / 12) : ℝ) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg ht0.le _)
    rw [clock_rpow, show -(-(1 / 12) * Sz z) = Sz z / 12 by ring] at h1
    linarith [Real.one_le_exp (show 0 ≤ Sz z / 12 by linarith)]
  have hpv : ∀ ω : (Torus3D z.H.L → Bool) × Sd R z, 0 ≤ (torusProductSpace z.H.L).prob ω.1 * wS R z ω.2 := fun ω =>
    mul_nonneg ((torusProductSpace z.H.L).prob_nonneg _) (auxWeight_nonneg _ _ _ _ _ _ _)
  refine
    { hp := fun η' => (torusProductSpace z.H.L).prob_nonneg _
      hp1 := (torusProductSpace z.H.L).sum_prob_eq_one
      hv := fun y => auxWeight_nonneg _ _ _ _ _ _ _
      hv1 := sum_auxWeight_eq_one _ _ _ _ _ _
      ht := clock_eq_exp z
      hL := ?_
      hend := ?_
      hsm := ?_
      hsize := ?_
      hrad := fun ω hω => (hgood _ hω).1
      hr₀ := ?_
      hFb := ?_
      hNb := ?_
      hGd := ?_
      hFi := ?_ }
  · have h := z.H.hL_ge_tm20
    change (z.H.clock z.H.m) ^ (-20 : ℝ) ≤ _ at h
    rw [clock_rpow, show -(-20 * Sz z) = 20 * Sz z by ring] at h
    exact h
  · -- Theorem A and the endpoints
    set G : Set ℝ := ⋃ ω : z.Om, ((repairedFinalCuts z.P z.H z.S0 (R.inp z) ω : Set ℝ) ∪
      badE (torusHam3DOf z.H.L z.σ (fullOmegaTrueSign ω)) (offM (Tmask (cr R z) ω)) (z.H.clock z.H.m)) with hG
    refine ⟨F ∪ G, hF.union (Set.finite_iUnion fun ω => (finite_toSet _).union (badE_finite _ _ _)), fun r hr hrK E h1 h2 hEF => ?_⟩
    have hE : E ∈ Set.Ioo z.P.u z.P.v := ⟨by linarith, by linarith⟩
    have hEF1 : E ∉ F := fun h => hEF (Or.inl h)
    have hEG : ∀ ω : z.Om, E ∉ (repairedFinalCuts z.P z.H z.S0 (R.inp z) ω : Set ℝ) ∧
        E ∉ badE (torusHam3DOf z.H.L z.σ (fullOmegaTrueSign ω)) (offM (Tmask (cr R z) ω)) (z.H.clock z.H.m) := fun ω =>
      ⟨fun h => hEF (Or.inr (Set.mem_iUnion.2 ⟨ω, Or.inl h⟩)), fun h => hEF (Or.inr (Set.mem_iUnion.2 ⟨ω, Or.inr h⟩))⟩
    set st : z.Om → GlobalStageState z.H.L := fun ω => repairedFinalState z.P z.H z.S0 (R.inp z) ω E with hst
    refine ⟨fun ω => (st (R.smp z ω.1 ω.2)).activeSet, fun ω => wEnd (st (R.smp z ω.1 ω.2)), fun ω => (st (R.smp z ω.1 ω.2)).fullRes,
      fun ω hω => ?_, ?_⟩
    · have hg := (hgood _ (of_mem_filter (p := fun ω : (Torus3D z.H.L → Bool) × Sd R z => R.smp z ω.1 ω.2 ∉ badEv (cr R z) j₀ r₀) hω)).2 E hE (hEG _).1
      have h3 := final_endPt R z (R.smp z ω.1 ω.2) hE (hEG _).1 hg.1 hg.2 (hEG _).2 hc hC0 hC1 hC2
      rw [R.smp_sign] at h3
      exact h3
    · have h3 := hA E hE hEF1 (2 * r) (even_two_mul r) (by omega) (by push_cast; exact hrK)
      push_cast at h3
      refine le_trans (le_of_eq ?_) h3
      have h5 := fun i1 i2 => re_filter (e := eS R z) (h := prob_smp R z) (_iA := inferInstance) (_iB := inferInstance) (_iO := inferInstance) (_iD := i1) (_iE := i2) (g := fun ω => endMom (st ω).activeSet (z.H.clock z.H.m) (st ω).fullRes (dT z.H.L) (2 * r))
        (F := fun ω => pr z ω * endMom (stR R z E z.H.m ω).activeSet (z.H.clock z.H.m) (stR R z E z.H.m ω).fullRes (dT z.H.L) (2 * r))
        (hF := fun ω => congrArg (fun s : GlobalStageState z.H.L => pr z ω * endMom s.activeSet (z.H.clock z.H.m) s.fullRes (dT z.H.L) (2 * r))
          (stR_final R z E ω).symm) (p := fun ω => ω ∉ badEv (cr R z) j₀ r₀)
      refine Eq.trans (sum_congr ?_ fun x _ => ?_) ((h5 (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)).trans (sum_congr ?_ fun ω _ => ?_))
      · congr
      · rfl
      · congr
      · rfl
  · -- sizes on the good event
    intro ω hω i
    have hrad := (hgood _ hω).1
    have hK : ∀ x, ((comp (torusGeo z.H.L) (Tmask (cr R z) (R.smp z ω.1 ω.2)) x).card : ℝ) ≤ 343 * Real.exp (Sz z / 4) := by
      intro x
      have h1 : comp (torusGeo z.H.L) (Tmask (cr R z) (R.smp z ω.1 ω.2)) x ⊆ univ.filter fun y => (torusGeo z.H.L).d x y ≤ r₀ :=
        fun y hy => mem_filter.2 ⟨mem_univ _, (comp_dist hy).trans (hrad x).le⟩
      have h2 : ((comp (torusGeo z.H.L) (Tmask (cr R z) (R.smp z ω.1 ω.2)) x).card : ℝ) ≤ (2 * (r₀ : ℝ) + 1) ^ 3 := by
        exact_mod_cast (card_le_card h1).trans ((torusGeo z.H.L).ball x r₀)
      refine h2.trans ?_
      have h3 : 2 * (r₀ : ℝ) + 1 ≤ 7 * Real.exp (Sz z / 12) := by
        linarith [Real.one_le_exp (show 0 ≤ Sz z / 12 by linarith), Real.exp_pos (Sz z / 12)]
      refine (pow_le_pow_left₀ (by positivity) h3 3).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring
    have h1 := cSize_le (G := torusGeo z.H.L) (T := Tmask (cr R z) (R.smp z ω.1 ω.2)) (K := 343 * Real.exp (Sz z / 4))
      (by linarith [Real.one_le_exp (show 0 ≤ Sz z / 4 by linarith)]) hK i
    have h2 : z.H.clock z.H.m * cSize (torusGeo z.H.L) (Tmask (cr R z) (R.smp z ω.1 ω.2)) i ≤ 126 * 343 * Real.exp (-(Sz z / 4)) := by
      refine (mul_le_mul_of_nonneg_left h1 ht0.le).trans ?_
      have e1 : z.H.clock z.H.m * Real.exp (Sz z / 4) ≤ Real.exp (-(Sz z / 4)) := by
        rw [clock_eq_exp, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      linarith
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    linarith
  · -- moments of the sizes
    have hgen : ∀ q : ℕ, (∀ x, Ex (fullP (cr R z)) (fun ω => ((comp (torusGeo z.H.L) (Tmask (cr R z) ω) x).card : ℝ) ^ q) ≤ 1 + 2 * 27 ^ q) →
        ∀ [DecidablePred fun ω : (Torus3D z.H.L → Bool) × Sd R z => R.smp z ω.1 ω.2 ∉ badEv (cr R z) j₀ r₀],
        ∑ ω ∈ univ.filter (fun ω : (Torus3D z.H.L → Bool) × Sd R z => R.smp z ω.1 ω.2 ∉ badEv (cr R z) j₀ r₀),
          (torusProductSpace z.H.L).prob ω.1 * wS R z ω.2 * ∑ i, cSize (torusGeo z.H.L) (Tmask (cr R z) (R.smp z ω.1 ω.2)) i ^ q ≤
          126 ^ q * (1 + 125 * (1 + 2 * 27 ^ q)) * Fintype.card (Torus3D z.H.L) := by
      intro q hq _
      have h0 : ∀ ω i, 0 ≤ cSize (torusGeo z.H.L) (Tmask (cr R z) ω) i ^ q := fun ω i => pow_nonneg (zero_le_one.trans (cSize_one i)) q
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => mul_nonneg (hpv ω) (sum_nonneg fun i _ => h0 _ i)).trans ?_
      rw [Fintype.sum_prod_type]
      refine (le_of_eq (re_sum (eS R z) (prob_smp R z) fun ω => ∑ i, cSize (torusGeo z.H.L) (Tmask (cr R z) ω) i ^ q)).trans ?_
      refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (cSize_pow_sum (G := torusGeo z.H.L) (T := Tmask (cr R z) ω) q)
        ((fullP (cr R z)).prob_nonneg ω)).trans ?_
      have e1 : ∑ ω, (fullP (cr R z)).prob ω * (126 ^ q * ((Fintype.card (Torus3D z.H.L) : ℝ) + 125 * ∑ x,
          ((comp (torusGeo z.H.L) (Tmask (cr R z) ω) x).card : ℝ) ^ q)) =
          126 ^ q * ((Fintype.card (Torus3D z.H.L) : ℝ) + 125 * ∑ x, Ex (fullP (cr R z)) (fun ω => ((comp (torusGeo z.H.L) (Tmask (cr R z) ω) x).card : ℝ) ^ q)) := by
        have e2 : ∀ ω, (fullP (cr R z)).prob ω * (126 ^ q * ((Fintype.card (Torus3D z.H.L) : ℝ) + 125 * ∑ x,
            ((comp (torusGeo z.H.L) (Tmask (cr R z) ω) x).card : ℝ) ^ q)) =
            126 ^ q * (Fintype.card (Torus3D z.H.L) : ℝ) * (fullP (cr R z)).prob ω +
              126 ^ q * 125 * ∑ x, (fullP (cr R z)).prob ω * ((comp (torusGeo z.H.L) (Tmask (cr R z) ω) x).card : ℝ) ^ q := fun ω => by
          rw [← mul_sum]; ring
        rw [sum_congr rfl fun ω _ => e2 ω, sum_add_distrib, ← mul_sum, ← mul_sum, (fullP (cr R z)).sum_prob_eq_one, sum_comm]
        unfold Ex; ring
      refine (le_of_eq e1).trans ?_
      have h3 := sum_le_sum fun x (_ : x ∈ (univ : Finset (Torus3D z.H.L))) => hq x
      rw [sum_const, nsmul_eq_mul, card_univ] at h3
      have h4 : (0 : ℝ) ≤ 126 ^ q := by positivity
      calc _ ≤ 126 ^ q * ((Fintype.card (Torus3D z.H.L) : ℝ) + 125 * (Fintype.card (Torus3D z.H.L) * (1 + 2 * 27 ^ q))) :=
            mul_le_mul_of_nonneg_left (by linarith) h4
        _ = _ := by ring
    have h9 := @hgen 612 hmom (fun _ => Classical.propDecidable _)
    exact h9
  · refine hr1.trans ?_
    have e1 : Real.exp (Sz z / 4) = Real.exp (Sz z / 12) * Real.exp (Sz z / 6) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : 2 ≤ Real.exp (Sz z / 6) := by linarith [Real.add_one_le_exp (Sz z / 6)]
    rw [e1]; nlinarith [Real.exp_pos (Sz z / 12)]
  · intro Z hZ x
    have h1 := aux_flipOnly_marginal z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m (R.inp z).P_priv (flipBad (cr R z) x Z)
    have h2 := hcomp.flip Z (by omega) x
    have h3 : ∀ n : ℕ, 2 ≤ n → 1 / (Z : ℝ) ^ n ≤ 1 / 4 := fun n hn => by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have h4 : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Z : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
        _ ≤ _ := pow_le_pow_right₀ (by linarith) hn
    refine le_trans (le_of_eq ?_) (h2.trans (h3 b' hb'))
    rw [← h1]
    refine sum_congr rfl fun y _ => congrArg _ ?_
    split_ifs <;> rfl
  · intro Z hZ x
    refine (le_of_eq (re_event (eS R z) (prob_smp R z) (numBad (cr R z) x Z))).trans ((hcomp.num Z (by omega) x).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · refine (le_of_eq (re_event' (eS R z) (prob_smp R z) (badEv (cr R z) j₀ r₀))).trans (hprob.trans ?_)
    rw [clock_rpow]
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by linarith)
  · intro Z hZ η' y x h1 h2
    by_contra h
    push Not at h
    have h3 : R.smp z η' y ∈ reachEv (cr R z) x Z := mem_filter.2 ⟨mem_univ _, reaches_of_rad (by omega) h⟩
    rcases mem_union.1 (hcomp.split Z x h3) with h4 | h4
    · exact h1 (mem_filter.1 h4).2
    · exact h2 h4

/-! ### Horizons with consecutive numbers of stages -/

variable (k) in
/-- **Horizons with bounded ratios of the final clocks.** -/
theorem exists_horizons_step {t₁ : ℝ} (ht₁ : 0 < t₁) (kf : Factor) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧ σ₁ ≤ min k.σ_exec (stage0SigmaThresh a b) ∧ ∀ σ : ℝ, 0 < σ → σ < σ₁ → ∃ zs : ℕ → Hz k,
      (∀ m, (zs m).σ = σ) ∧ (∀ m, (zs m).H.clock 0 ≤ t₁) ∧
      (∀ m, ((zs m).H.L : ℝ) ≤ 4 * ((zs m).H.clock (zs m).H.m) ^ (-20 : ℝ)) ∧
      Tendsto (fun m => (zs m).H.clock (zs m).H.m) atTop (𝓝 0) ∧
      ∀ m, (zs m).H.clock (zs m).H.m ≤ 4 / k.q * (zs (m + 1)).H.clock (zs (m + 1)).H.m := by
  have hq0 : 0 < k.q := by linarith [k.hq_lo]
  have h := bandUV_spec ha hab hb
  have hth : 0 < stage0TimeThresh (bandDelta (bandU a b) (bandV a b)) :=
    stage0TimeThresh_pos (bandDelta_pos h.1 h.2.2.2.1)
  set s : ℝ := min 1 (min t₁ (stage0TimeThresh (bandDelta (bandU a b) (bandV a b)))) with hs
  have hs0 : 0 < s := lt_min one_pos (lt_min ht₁ hth)
  refine ⟨min (min k.σ_exec (stage0SigmaThresh a b)) (Real.sqrt s / 2),
    lt_min (lt_min k.hσ_pos (stage0SigmaThresh_pos ha hab hb)) (by positivity), min_le_left _ _, fun σ hσ0 hσ => ?_⟩
  have h4s : 4 * σ ^ 2 ≤ s := by
    have h1 : 2 * σ ≤ Real.sqrt s := by linarith [hσ.trans_le (min_le_right _ _)]
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    rw [Real.sq_sqrt hs0.le] at h2; linarith
  have e1 : 4 * σ ^ 2 ≤ 1 := h4s.trans (min_le_left _ _)
  have e2 : 4 * σ ^ 2 ≤ t₁ := h4s.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 := h4s.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨m₀, hm₀⟩ := exists_horizon_threshold hq0 k.hq_lt1 hσ0
  have hm : ∀ m, 0 < m₀ + m ∧ k.q ^ (m₀ + m) ≤ min (3 / 4) (σ ^ 2) := fun m => hm₀ _ (Nat.le_add_right _ _)
  let zs : ℕ → Hz k := fun m => mkHz k σ hσ0 (hσ.trans_le (min_le_left _ _)) e1 e4 (m₀ + m) (hm m).1 (hm m).2 kf
  have hc : ∀ m, (zs m).H.clock 0 ≤ 4 * σ ^ 2 := fun m => mkHz_clock0 _ _ _ _ _ _ _ _ _
  have h34 : ∀ m, k.q ^ (m₀ + m) ≤ 3 / 4 := fun m => (hm m).2.trans (min_le_left _ _)
  have hlam : ∀ m, Replay.lambdaSq σ k.q (m₀ + m) ≤ 4 * σ ^ 2 := fun m => by
    unfold Replay.lambdaSq; rw [div_le_iff₀ (by linarith [h34 m])]
    nlinarith [sq_nonneg σ, h34 m]
  refine ⟨zs, fun _ => rfl, fun m => (hc m).trans e2, fun m => ?_, ?_, fun m => ?_⟩
  · refine sideOf_le_rpow ((zs m).H.clock_pos _) ?_
    change Replay.lambdaSq σ k.q (m₀ + m) * k.q ^ (m₀ + m) ≤ 3 / 4
    nlinarith [pow_pos hq0 (m₀ + m), h34 m, hlam m]
  · exact (clockM_tendsto (k := k) σ).comp ((tendsto_add_atTop_nat m₀).congr fun m => add_comm m m₀)
  · change Replay.lambdaSq σ k.q (m₀ + m) * k.q ^ (m₀ + m) ≤
      4 / k.q * (Replay.lambdaSq σ k.q (m₀ + (m + 1)) * k.q ^ (m₀ + (m + 1)))
    have h1 : σ ^ 2 ≤ Replay.lambdaSq σ k.q (m₀ + (m + 1)) := by
      have h2 := h34 (m + 1)
      have h3 := pow_pos hq0 (m₀ + (m + 1))
      unfold Replay.lambdaSq; rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg σ]
    have h4 : 4 / k.q * (Replay.lambdaSq σ k.q (m₀ + (m + 1)) * k.q ^ (m₀ + (m + 1))) =
        4 * Replay.lambdaSq σ k.q (m₀ + (m + 1)) * k.q ^ (m₀ + m) := by
      rw [← Nat.add_assoc, pow_succ]; field_simp
    rw [h4]
    exact mul_le_mul_of_nonneg_right ((hlam m).trans (by linarith)) (pow_pos hq0 _).le

/-! ### The result -/

lemma horD_congr {L : ℕ} [NeZero L] {σ σ' : ℝ} (h : σ = σ') {Y : Type} [Fintype Y] {p : (Torus3D L → Bool) → ℝ} {v : Y → ℝ}
    {Good : (Torus3D L → Bool) × Y → Prop} {T : (Torus3D L → Bool) × Y → Torus3D L → Prop}
    {t Sg c C Cm δ c₁ c₂ K₀ a CA Cη cη η : ℝ} {Y₀ r₀ : ℕ} {Fb : ℕ → Y → Torus3D L → Prop}
    {Nb : ℕ → (Torus3D L → Bool) → Y → Torus3D L → Prop} (hD : HorD σ p v Good T t Sg c C Cm δ c₁ c₂ K₀ a CA Cη cη η Y₀ r₀ Fb Nb) :
    HorD σ' p v Good T t Sg c C Cm δ c₁ c₂ K₀ a CA Cη cη η Y₀ r₀ Fb Nb := h ▸ hD

/-- **Theorem B from Theorem A.** `[c₁, c₂]` is any interval inside the energy band of the run; the band contains `[a, b]`. -/
theorem resolventFourth_of_theoremA (R : Rows k) (hA : TheoremA R) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → ∀ c₁ c₂ : ℝ, bandU a b < c₁ → c₁ ≤ c₂ → c₂ < bandV a b →
      ResolventFourth σ c₁ c₂ := by
  obtain ⟨σA, hσA, hA⟩ := hA
  obtain ⟨tg, Cg, htg, hCg, hgood⟩ := Rows.exists_good R
  obtain ⟨tc, Cp, cη, η, htc, hCp, hcη, hη, hcomp⟩ := Rows.exists_components R
  obtain ⟨σ₁, hσ₁, hσ₁', hzs⟩ := exists_horizons_step k (lt_min htg htc) Factor.one
  refine ⟨min σA σ₁, lt_min hσA hσ₁, fun σ hσ hσ' c₁ c₂ h1 h12 h2 => ?_⟩
  obtain ⟨CA, hCA, hA⟩ := hA σ hσ (hσ'.trans_le (min_le_left _ _))
  have hσs : σ < σ₁ := hσ'.trans_le (min_le_right _ _)
  set P : ScaleParams := bandP ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) k.σ_exec σ hσ (hσs.trans_le hσ₁') with hP
  -- constants
  set c : ℝ := min P.c_r 1 with hc
  set C : ℝ := max 1 (max P.C_r (entC P)) with hC
  set e : ℝ := max 2 (2 / η) with he
  set δ : ℝ := min (c₁ - bandU a b) (bandV a b - c₂) with hδ
  have hc0 : 0 < c := lt_min P.hcr_pos one_pos
  have hC1 : 1 ≤ C := le_max_left _ _
  have he2 : 2 ≤ e := le_max_left _ _
  have heη : 2 ≤ e * η := (div_le_iff₀ hη).1 (le_max_right _ _)
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨K₀, hK0, hmain⟩ := horizon_fourth σ (c := c) (C := C) (Cm := 126 ^ 612 * (1 + 125 * (1 + 2 * 27 ^ 612))) (δ := δ) (c₁ := c₁) (c₂ := c₂)
    (a := e) (Cη := Cp + Cg) (cη := cη) (η := η) hc0 (min_le_right _ _) hC1 (by positivity) hδ0 h12 (by linarith) (by linarith) hcη hη heη 2
  obtain ⟨S₀, Cf, hS0, hCf, hmain⟩ := hmain CA hCA
  obtain ⟨SA, hA⟩ := hA K₀ (1 / e) hK0 (by positivity) (by rw [div_lt_one (by linarith)]; linarith)
  obtain ⟨zs, z1, z2, z3, z4, z5⟩ := hzs σ hσ hσs
  -- long horizons
  have hS : Tendsto (fun m => Sz (zs m)) atTop atTop := by
    have h3 : Tendsto (fun m => Real.log ((zs m).H.clock (zs m).H.m)) atTop atBot := by
      refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨z4, Eventually.of_forall fun m => (zs m).H.clock_pos _⟩)
    refine (tendsto_neg_atBot_atTop.comp h3).congr fun m => ?_
    change -Real.log _ = Real.log (1 / (zs m).H.clock (zs m).H.m)
    rw [one_div, Real.log_inv]
  have hsm : Tendsto (fun m => 4 * C ^ 2 * (126 * 343) * Real.exp (-(Sz (zs m) / 4))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun m => Real.exp (-(Sz (zs m) / 4))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hS.atTop_div_const (by norm_num))
    simpa using h3.const_mul (4 * C ^ 2 * (126 * 343))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 ((hS.eventually_ge_atTop (max S₀ SA)).and (hsm.eventually_le_const one_pos))
  refine ⟨fun m => (zs (m + m₀)).H.L, fun m => inferInstance, fun m => (zs (m + m₀)).H.clock (zs (m + m₀)).H.m, Cf, 4 / k.q,
    fun m => (zs (m + m₀)).H.clock_pos _, fun m => (zs (m + m₀)).H.clock_le_one _, (tendsto_add_atTop_iff_nat m₀).2 z4,
    fun m => ?_, fun m => (zs (m + m₀)).H.hL_ge_tm20, fun m => ?_⟩
  · have h3 := z5 (m + m₀)
    change _ ≤ 4 / k.q * (zs (m + 1 + m₀)).H.clock (zs (m + 1 + m₀)).H.m
    rw [show m + 1 + m₀ = m + m₀ + 1 by ring]; exact h3
  · obtain ⟨g1, g2⟩ := hm₀ (m + m₀) (Nat.le_add_left _ _)
    set z := zs (m + m₀) with hz
    have hzσ : z.σ = σ := z1 _
    have hPz : z.P = P := P_eq z hzσ hσ (hσs.trans_le hσ₁')
    have hSz := (le_max_left S₀ SA).trans g1
    obtain ⟨j₀, j1, j2, j3⟩ := exists_start z
    obtain ⟨F, hF, hAF⟩ := hA z hzσ (z3 _) ((le_max_right S₀ SA).trans g1) j₀ ⟨j1, j2, j3⟩
    obtain ⟨g3, g4⟩ := hgood z ((z2 _).trans (min_le_left _ _)) (z3 _) j₀ _ j1 j2 (Nat.le_ceil _)
    obtain ⟨g5, g6⟩ := hcomp z ((z2 _).trans (min_le_right _ _))
    have hD := run_horD R z (c := c) (C := C) (c₁ := c₁) (c₂ := c₂) (δ := δ) (e := e) (by norm_num) g5 (g6 612 (by norm_num)) g3
      (fun ω hω => ⟨(g4 ω hω).2.1, fun E hE hnc => by
        obtain ⟨a1, -, a3⟩ := (g4 ω hω).2.2 z.H.m le_rfl (j1.trans z.H.hJ_le) E hE hnc
        exact ⟨a1, a3⟩⟩) hF
      (fun E hE hEF p p1 p2 p3 => hAF E hE hEF p p1 p2 p3 _)
      (by rw [hPz]; exact min_le_left _ _) (by linarith) (by rw [hPz]; exact (le_max_left _ _).trans (le_max_right _ _))
      (by rw [hPz]; exact (le_max_right _ _).trans (le_max_right _ _))
      (by change bandU a b ≤ _; linarith [min_le_left (c₁ - bandU a b) (bandV a b - c₂)])
      (by change _ ≤ bandV a b; linarith [min_le_right (c₁ - bandU a b) (bandV a b - c₂)]) hCp.le hCg.le (hS0.trans hSz) g2
    refine hmain (horD_congr hzσ hD) hSz ?_
    have h3 := z3 (m + m₀)
    rw [← hz, clock_rpow, show -(-20 * Sz z) = 20 * Sz z by ring] at h3
    exact h3

end

end Anderson3D.MomRun
