import Anderson3D.AugSweepProb
import Anderson3D.AugRunLarge
import Anderson3D.AugRunAll

/-!
# The augmented sweep, part 30: the estimate for the finished run

* **`sweepEstimate_run`**: `SweepEstimate V` for all constants with `ViolRows c`, the tails `FinTail` and the cuts
  `FinExact`. Below the clock threshold of `run_small` the errors are at most `√(C² t^(2 a₂) + Y)` with `E Y ≤ C t^60`;
  above it `run_large` bounds them by a constant. The majorant is the least one over a finite family of diagonals (`0`,
  `1`, and the phase of `A_x²` at each site), so it is measurable in the energy.
* **`exists_sweepEstimate`**: one choice of constants for every compact band inside `(-6, 6)`, for which the estimate
  holds and for which late stages exist. So the estimate is not empty.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.GapA.Exec Anderson3D.GapAL
open Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapAUniform
open AndersonTools

noncomputable section

set_option linter.unusedSectionVars false

/-- The family of diagonals: at each site `0`, `1` or the phase of `A²`. -/
def diagV {L : ℕ} (A : Torus3D L → ℝ → ℂ) (i : Torus3D L → Fin 3) (E : ℝ) (x : Torus3D L) : ℂ :=
  if i x = 0 then 0 else if i x = 1 then 1 else A x E ^ 2 / (‖A x E‖ : ℂ) ^ 2

lemma diagV_meas {L : ℕ} {A : Torus3D L → ℝ → ℂ} (h : ∀ x, Measurable (A x)) (i : Torus3D L → Fin 3) (x : Torus3D L) :
    Measurable fun E => diagV A i E x := by
  unfold diagV
  by_cases h0 : i x = 0
  · simp only [h0, ite_true]; exact measurable_const
  by_cases h1 : i x = 1
  · simp only [h1]; exact measurable_const
  simp only [h0, h1, ite_false]
  exact ((h x).pow_const 2).div ((Complex.measurable_ofReal.comp (h x).norm).pow_const 2)

lemma diagV_norm {L : ℕ} (A : Torus3D L → ℝ → ℂ) (i : Torus3D L → Fin 3) (E : ℝ) (x : Torus3D L) :
    ‖diagV A i E x‖ ≤ 1 := by
  unfold diagV
  split_ifs
  · simp
  · simp
  · rw [norm_div, norm_pow, norm_pow, Complex.norm_real, norm_norm]
    exact div_self_le_one _

/-- Every allowed diagonal is in the family. -/
lemma diagV_surj {L : ℕ} [NeZero L] {st : GlobalStageState L} {A : Torus3D L → ℝ → ℂ} {E : ℝ}
    (hA : ∀ x, A x E = st.siteA x) {W : Torus3D L → ℂ} (hW : PhaseV st W) : ∃ i, diagV A i E = W := by
  have h : ∀ x, ∃ j : Fin 3, (if j = 0 then 0 else if j = 1 then 1 else A x E ^ 2 / (‖A x E‖ : ℂ) ^ 2) = W x := fun x => by
    rcases hW x with h1 | h1 | h1
    · exact ⟨0, by rw [h1]; simp⟩
    · exact ⟨1, by rw [h1]; simp⟩
    · exact ⟨2, by rw [h1, hA x]; simp⟩
  choose i hi using h
  exact ⟨i, funext hi⟩

lemma StageErr.nn {L k : ℕ} [NeZero L] {q t X : ℝ} {r r' : Diffu.StageRec L} {sh : Fin k → Diffu.Shape}
    (h : StageErr q t r r' sh X) : 0 ≤ X := h.F.1

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {c : Consts4 ha hab hb}

/-- **The augmented sweep, for the finished run.** -/
theorem sweepEstimate_run (V : ViolRows c) (hT : ∃ C : ℝ, 1 ≤ C ∧ FinTail C c.k) (hF : FinExact c.k) :
    SweepEstimate V := by
  intro hsm k sh
  obtain ⟨Ct, hCt, hT⟩ := hT
  obtain ⟨C₁, t₀, h1, ht₀, hsmall⟩ := run_small V hsm hCt hT sh
  obtain ⟨C₂, h2, hlarge⟩ := run_large V hsm ht₀ sh
  set C := max C₁ (C₂ * t₀ ^ (-rateExp)) with hC
  have hC1 : C₁ ≤ C := le_max_left _ _
  have hC0 : 1 ≤ C := h1.trans hC1
  refine ⟨C, hC0, ?_⟩
  intro z N n₀ G₀ G n hn hn1 hlate
  have t0 := z.H.clock_pos n
  have l0 := z.H.clock_le_one n
  have hex : ∀ ω : z.Om, ∃ X₀ : ℝ → ℝ, Measurable X₀ ∧ ∀ E ∈ Ioo z.P.u z.P.v, E ∉ excE V z G₀ G →
      StageErr z.P.q (z.H.clock n) (recOf ((runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E))
        (recOf ((runOf (V.rows z) G ω (n + 1) hn).state E)) sh (X₀ E) ∧
      ∀ W X, PhaseV ((runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E) W →
        StageErrV z.P.q (z.H.clock n) (recOf ((runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E))
          (recOf ((runOf (V.rows z) G ω (n + 1) hn).state E)) sh W X → X₀ E ≤ X := fun ω => by
    obtain ⟨r, hr, e⟩ := run_recMeas V hF z G₀ G ω n (Nat.le_of_succ_le hn)
    obtain ⟨r', hr', e'⟩ := run_recMeas V hF z G₀ G ω (n + 1) hn
    have hm := (run_exactMeas V hF z G₀ G ω n (Nat.le_of_succ_le hn)).2
    set S := Ioo z.P.u z.P.v \ (excE V z G₀ G : Set ℝ)
    obtain ⟨X₀, m1, m2, m3⟩ := exists_least_majorant hr hr' z.P.q (z.H.clock n) sh
      (diagV fun x => S.indicator fun E => ((runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E).siteA x)
      (diagV_meas hm.A) (diagV_norm _)
    refine ⟨X₀, m1, fun E hE hoff => ?_⟩
    rw [← e E hE hoff, ← e' E hE hoff]
    refine ⟨m2 E, fun W X hW hX => ?_⟩
    obtain ⟨i, hi⟩ := diagV_surj (A := fun x => S.indicator fun E =>
      ((runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E).siteA x) (E := E)
      (fun x => Set.indicator_of_mem (show E ∈ S from ⟨hE, by exact_mod_cast hoff⟩) _) hW
    exact m3 E X i (by rw [hi]; exact hX)
  choose X hXm hX using hex
  refine ⟨X, hXm, fun E hE hoff => ⟨fun ω => (hX ω E hE hoff).1, fun A => ?_⟩⟩
  set Q := fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I) with hQ
  have hP : Q.eventProb A = ∑ ω ∈ A, Q.prob ω := rfl
  have ht2 : 0 ≤ z.H.clock n ^ (2 * rateExp) := Real.rpow_nonneg t0.le _
  rcases le_total (z.H.clock n) t₀ with ht | ht
  · obtain ⟨Y, y0, y1, y2⟩ := hsmall z G₀ G n hn hn1 hlate ht E hE hoff
    have hb : ∀ ω, X ω E ^ 2 ≤ C₁ ^ 2 * z.H.clock n ^ (2 * rateExp) + Y ω := fun ω => by
      obtain ⟨W, hW, h3⟩ := y2 ω
      have h4 := (hX ω E hE hoff).2 W _ hW h3
      have h5 : 0 ≤ C₁ ^ 2 * z.H.clock n ^ (2 * rateExp) + Y ω := add_nonneg (by positivity) (y0 ω)
      exact (pow_le_pow_left₀ (hX ω E hE hoff).1.nn h4 2).trans_eq (Real.sq_sqrt h5)
    have h6 : ∑ ω ∈ A, Q.prob ω * X ω E ^ 2 ≤
        C₁ ^ 2 * z.H.clock n ^ (2 * rateExp) * Q.eventProb A + ∑ ω ∈ A, Q.prob ω * Y ω := by
      rw [hP, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      refine (mul_le_mul_of_nonneg_left (hb ω) (Q.prob_nonneg ω)).trans (le_of_eq ?_)
      ring
    have h7 : ∑ ω ∈ A, Q.prob ω * Y ω ≤ C₁ * z.H.clock n ^ (60 : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        fun ω _ _ => mul_nonneg (Q.prob_nonneg ω) (y0 ω)).trans y1
    have hPA : 0 ≤ Q.eventProb A := by rw [hP]; exact Finset.sum_nonneg fun ω _ => Q.prob_nonneg ω
    refine h6.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) hC1 2) ht2) hPA) (h7.trans ?_))
    exact mul_le_mul hC1 (Real.rpow_le_rpow_of_exponent_ge t0 l0 (by norm_num)) (by positivity) (by linarith)
  · have hb : ∀ ω, X ω E ^ 2 ≤ C ^ 2 * z.H.clock n ^ (2 * rateExp) := fun ω => by
      have h4 := (hX ω E hE hoff).2 _ _ (fun _ => Or.inl rfl) (hlarge z G₀ G n hn hn1 hlate ht E hE hoff ω)
      have h5 : C₂ ≤ C * z.H.clock n ^ rateExp := by
        have h6 : t₀ ^ (-rateExp) * t₀ ^ rateExp = 1 := by rw [← Real.rpow_add ht₀, neg_add_cancel, Real.rpow_zero]
        have h7 := Real.rpow_le_rpow ht₀.le ht rateExp_pos.le
        calc C₂ = C₂ * t₀ ^ (-rateExp) * t₀ ^ rateExp := by rw [mul_assoc, h6, mul_one]
          _ ≤ _ := mul_le_mul (le_max_right _ _) h7 (by positivity) (by linarith)
      refine (pow_le_pow_left₀ (hX ω E hE hoff).1.nn (h4.trans h5) 2).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast (z.H.clock n ^ rateExp), ← Real.rpow_mul t0.le]
      congr 2
      push_cast; ring
    have h6 : ∑ ω ∈ A, Q.prob ω * X ω E ^ 2 ≤ C ^ 2 * z.H.clock n ^ (2 * rateExp) * Q.eventProb A := by
      rw [hP, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [mul_comm (C ^ 2 * _)]
      exact mul_le_mul_of_nonneg_left (hb ω) (Q.prob_nonneg ω)
    exact h6.trans (le_add_of_nonneg_right (by positivity))

/-- **The estimate is not empty.** One choice of constants with `ViolRows`, small slots, tails and cuts, for which the
sweep estimate holds; and for these constants every small disorder has horizons of any length with late stages. -/
theorem exists_sweepEstimate (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (kf : Factor) {q₁ τ : ℝ} (hq₁ : q₁ < 1) (hτ : 0 < τ) :
    ∃ (c : Consts4 ha hab hb) (V : ViolRows c), q₁ ≤ c.k.q ∧ SmallSlots c ∧ (∀ z : Hz c.k, z.σ ≤ τ) ∧ SweepEstimate V ∧
      ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₁ → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ M : ℕ, ∃ z : Hz c.k, z.σ = σ ∧ M ≤ z.H.m ∧
        n₀ + 1 ≤ z.H.m ∧ ∀ n, n₀ ≤ n → z.H.clock n ^ Freedman.aPar < z.H.lam := by
  classical
  have hCp : 1 ≤ cPre4 a b 1 (2 * stage0Csp) :=
    (cPre3_ge_one ha hab hb zero_le_one (mul_nonneg zero_le_two stage0Csp_nn)).trans (cPre3_le_cPre4 ha hab hb _ _)
  have key : ∀ q : ℝ, ∃ t₀ ℓ₀ : ℝ, 0 < t₀ ∧ 0 < ℓ₀ ∧ ∀ (h1 : 3 / 4 < q) (h2 : q < 1) (P : ScaleParams),
      fld P = fld (bandRef ha hab hb q h1 h2 4096 (by norm_num)) → ∀ {H : HorizonConfig P} {s l : ℕ}
        (T : TileConfig P H s l), T.B_cap ≤ Freedman.BPar → T.t ≤ t₀ → H.lam ≤ ℓ₀ →
          SlotSmall T (cPre4 a b 1 (2 * stage0Csp)) := fun q => by
    by_cases h : 3 / 4 < q ∧ q < 1
    · obtain ⟨t₀, ℓ₀, p1, p2, p3⟩ := exists_slotSmall (bandRef ha hab hb q h.1 h.2 4096 (by norm_num)) Freedman.BPar hCp
      exact ⟨t₀, ℓ₀, p1, p2, fun _ _ => p3⟩
    · exact ⟨1, 1, one_pos, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose t₀ ℓ₀ p1 p2 p3 using key
  obtain ⟨Ct, hCt, hfull⟩ := exists_fullRows ha hab hb
  obtain ⟨c, c1, -, c3, c4, V, -, -, -, -, hT, hF⟩ := hfull hq₁ hτ (fun q _ _ _ _ => ℓ₀ q)
    (fun q _ _ _ _ t => t ≤ t₀ q) (fun q _ _ _ _ => p2 q)
    fun q _ _ _ _ => Filter.mem_of_superset (Ioc_mem_nhdsGT (p1 q)) fun _ h => h.2
  have hsm : SmallSlots c := fun z s i => by
    rw [c3]
    exact p3 c.k.q c.k.hq_lo c.k.hq_lt1 z.P rfl (z.I.cfg s i false) le_rfl ((c4 z).2.2 s) (c4 z).1
  exact ⟨c, V, c1, hsm, fun z => (c4 z).2.1, sweepEstimate_run V ⟨_, hCt _, hT⟩ hF, exists_late_stage c.k kf⟩

end

end Anderson3D.AugSweep
