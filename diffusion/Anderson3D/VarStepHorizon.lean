import Anderson3D.VarStepUniform
import Anderson3D.VarStepReach

/-!
# One sequence of horizons for all small dampings, with one depth and one bound

* `HorSeq` : a sequence of horizons of the finished run, each with its own constant step `q_n`. All have the same `σ`, the
  same depth `D`, and constants bounded by the same `N`. The steps tend to `q*`, the stage numbers to infinity, the final clocks
  to zero, and the final clocks reach every small number up to a factor tending to one.
* **`exists_horSeq`** : such sequences exist, for every `q*` in an interval, every small `σ`, avoiding any countable set of steps.
* **`HorSeq.end_step`** : the approximation of the masked endpoint entries by step functions, with one error bound `N (1 - 1/N)^j`
  and one bound for the number of cells, along the whole sequence. It is `Bdry.exists_end_step` for steps which vary.
-/

namespace Anderson3D.VarStep

open scoped BigOperators
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.Buf0 Anderson3D.GapC
open Anderson3D.Multiscale.MasterRepair (coreOfRun)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **A sequence of horizons with uniform constants.** -/
structure HorSeq (X : Extra ha hab hb) (D N : ℕ) (β qs σ t₁ : ℝ) (kf : Factor) (M : Set ℝ) where
  c : ℕ → Consts4 ha hab hb
  R : ∀ n, Rows (c n).k
  z : ∀ n, Hz (c n).k
  kappa : ∀ n, (z n).H.κ = kf
  depth : ∀ n, (c n).D = D
  unif : ∀ n, Unif (c n) (R n) N
  extra : ∀ n, X (c n) (R n) N
  q_lt : ∀ n, (c n).k.q < β
  q_avoid : ∀ n, (c n).k.q ∉ M
  sigma : ∀ n, (z n).σ = σ
  clock_le : ∀ n, (z n).H.clock 0 ≤ t₁
  clock_le_inv : ∀ n, (z n).H.clock 0 ≤ (N : ℝ)⁻¹
  L_ge : ∀ n, ((z n).H.clock (z n).H.m) ^ (-20 : ℝ) ≤ ((z n).H.L : ℝ)
  L_le : ∀ n, ((z n).H.L : ℝ) ≤ 4 * ((z n).H.clock (z n).H.m) ^ (-20 : ℝ)
  q_lim : Tendsto (fun n => (c n).k.q) atTop (𝓝 qs)
  m_lim : Tendsto (fun n => (z n).H.m) atTop atTop
  T_lim : Tendsto (fun n => (z n).H.clock (z n).H.m) atTop (𝓝 0)
  reach : ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ n, |(z n).H.clock (z n).H.m / s - 1| ≤ ε

/-- The common part of the thresholds: `t₁`, `1/N` and the threshold of stage 0. -/
def clockOne (a b : ℝ) (N : ℕ) (t₁ : ℝ) : ℝ :=
  min 1 (min t₁ (min (N : ℝ)⁻¹ (stage0TimeThresh (bandDelta (bandU a b) (bandV a b)))))

/-- The bound for `σ`. It depends on the band, `N` and `t₁` only. -/
def sigmaOne (a b : ℝ) (N : ℕ) (t₁ : ℝ) : ℝ := min (min (N : ℝ)⁻¹ (stage0SigmaThresh a b)) (Real.sqrt (clockOne a b N t₁) / 2)

lemma good_N_pos {X : Extra ha hab hb} {D N : ℕ} {I : Set ℝ} (hF : Fat {q | Good X q D N} I) (hI : IsOpen I)
    (hne : I.Nonempty) : (0 : ℝ) < N := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨q, hq, -⟩ := hF.exists_near hI hx one_pos countable_empty
  obtain ⟨c, R, -, -, U, -⟩ := hq
  exact U.N_pos'

lemma clockOne_pos (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {N : ℕ} (hN : (0 : ℝ) < N) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    0 < clockOne a b N t₁ := by
  have h := bandUV_spec ha hab hb
  exact lt_min one_pos (lt_min ht₁ (lt_min (inv_pos.2 hN) (stage0TimeThresh_pos (bandDelta_pos h.1 h.2.2.2.1))))

lemma sigmaOne_pos (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {X : Extra ha hab hb} {D N : ℕ} {α β : ℝ}
    (hF : Fat {q | Good X q D N} (Ioo α β)) (hne : (Ioo α β).Nonempty) {t₁ : ℝ} (ht₁ : 0 < t₁) : 0 < sigmaOne a b N t₁ := by
  have hN := good_N_pos hF isOpen_Ioo hne
  have := clockOne_pos ha hab hb hN ht₁
  exact lt_min (lt_min (inv_pos.2 hN) (stage0SigmaThresh_pos ha hab hb)) (by positivity)

/-- The sequence from a large set of good steps. -/
theorem horSeq_of_fat {X : Extra ha hab hb} {D N : ℕ} {α β : ℝ} (h2 : 3 / 4 < α) (h4 : β < 1)
    (hF : Fat {q | Good X q D N} (Ioo α β)) {qs : ℝ} (hqs : qs ∈ Ioo α β) {t₁ : ℝ} (ht₁ : 0 < t₁)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ < sigmaOne a b N t₁) (kf : Factor) {M : Set ℝ} (hM : M.Countable) :
    Nonempty (HorSeq X D N β qs σ t₁ kf M) := by
  have hN := good_N_pos hF isOpen_Ioo ⟨qs, hqs⟩
  have hs0 := clockOne_pos ha hab hb hN ht₁
  set s : ℝ := clockOne a b N t₁ with hs
  have h4s : 4 * σ ^ 2 ≤ s := by
    have k1 : 2 * σ ≤ Real.sqrt s := by linarith [hσ.trans_le (min_le_right _ _)]
    have k2 := pow_le_pow_left₀ (by linarith) k1 2
    rw [Real.sq_sqrt hs0.le] at k2; linarith
  have e1 : 4 * σ ^ 2 ≤ 1 := h4s.trans (min_le_left _ _)
  have e2 : 4 * σ ^ 2 ≤ t₁ := h4s.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : 4 * σ ^ 2 ≤ (N : ℝ)⁻¹ := h4s.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e4 := h4s.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨q, m, H, q1, q2, q3, q4⟩ := exists_reach hF hqs (by linarith [hqs.1]) (hqs.2.trans h4) hσ0 hM
  choose g1 g2 g3 g4 g5 g6 g7 using H
  choose c R c1 c2 c3 c4 using g1
  have hσ' : ∀ n, σ < min (c n).k.σ_exec (stage0SigmaThresh a b) := fun n =>
    (hσ.trans_le (min_le_left _ _)).trans_le (min_le_min_right _ (c3 n).le_σ_exec)
  have hqm : ∀ n, (c n).k.q ^ m n ≤ min (3 / 4) (σ ^ 2) := fun n => by rw [c1 n]; exact g7 n
  let z : ∀ n, Hz (c n).k := fun n => mkHz (c n).k σ hσ0 (hσ' n) e1 e4 (m n) (g6 n) (hqm n) kf
  have hc : ∀ n, (z n).H.clock 0 ≤ 4 * σ ^ 2 := fun n => mkHz_clock0 _ _ _ _ _ _ _ _ _
  have hT : ∀ n, (z n).H.clock (z n).H.m = Replay.clockM σ (q n) (m n) (m n) := fun n => by
    change Replay.clockM σ (c n).k.q (m n) (m n) = _
    rw [c1 n]
  exact ⟨{ c := c, R := R, z := z, kappa := fun _ => rfl, depth := c2, unif := c3, extra := c4
           q_lt := fun n => by rw [c1 n]; exact (g2 n).2
           q_avoid := fun n => by rw [c1 n]; exact g3 n
           sigma := fun _ => rfl
           clock_le := fun n => (hc n).trans e2
           clock_le_inv := fun n => (hc n).trans e3
           L_ge := fun n => (z n).H.hL_ge_tm20
           L_le := fun n => by
             refine sideOf_le_rpow ((z n).H.clock_pos _) ?_
             have h5 : (c n).k.q ^ m n ≤ 3 / 4 := (hqm n).trans (min_le_left _ _)
             have h6 : Replay.lambdaSq σ (c n).k.q (m n) ≤ 1 := by
               unfold Replay.lambdaSq; rw [div_le_one (by linarith)]; linarith
             have h7 : 0 < (c n).k.q ^ m n := pow_pos (by linarith [(c n).k.hq_lo]) _
             change Replay.lambdaSq σ (c n).k.q (m n) * (c n).k.q ^ m n ≤ 3 / 4
             nlinarith
           q_lim := by simpa only [c1] using q1
           m_lim := q2
           T_lim := by simpa only [hT] using q3
           reach := fun ε hε => by simpa only [hT] using q4 ε hε }⟩

/-- **Existence.** The order: `w`, `X`; then `D, N` and the interval; then `t₁` and `σ`; then `q*`; then the set `M`. -/
theorem exists_horSeq {X : Extra ha hab hb} (hX : Source X) {w : ℝ} (hw : 0 < w) :
    ∃ (D N : ℕ) (α β : ℝ), α < β ∧ 3 / 4 < α ∧ 1 - w < α ∧ β < 1 ∧ ∀ t₁ : ℝ, 0 < t₁ →
      ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₁ → ∀ qs ∈ Ioo α β, ∀ (kf : Factor) (M : Set ℝ), M.Countable →
        Nonempty (HorSeq X D N β qs σ t₁ kf M) := by
  obtain ⟨D, N, α, β, h1, h2, h3, h4, hF⟩ := exists_fat_good hX hw
  exact ⟨D, N, α, β, h1, h2, h3, h4, fun t₁ ht₁ => ⟨sigmaOne a b N t₁, sigmaOne_pos ha hab hb hF (nonempty_Ioo.2 h1) ht₁,
    fun σ hσ0 hσ qs hqs kf M hM => horSeq_of_fat h2 h4 hF hqs ht₁ hσ0 hσ kf hM⟩⟩

namespace HorSeq

variable {X : Extra ha hab hb} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ} (S : HorSeq X D N β qs σ t₁ kf M)
include S

/-- Precision of the stored records along the sequence. -/
lemma prec (n : ℕ) : PrecSmall (S.z n).P (S.z n).H := (S.unif n).prec _ (S.clock_le_inv n)

/-- Mask bounds with the same constants along the sequence. -/
lemma mask (n : ℕ) : MaskBounds ((S.R n).inp (S.z n)) ((S.R n).geo (S.z n)) (S.R n).fam.c_ord_cut (S.R n).fam.c_clr_cut
    N N (N : ℝ)⁻¹ (N : ℝ)⁻¹ (N : ℝ)⁻¹ := (S.unif n).mask _ (S.clock_le_inv n) (S.L_le n)

/-- The clocks are below one geometric sequence. -/
lemma clock_le_pow (n j : ℕ) : (S.z n).H.clock j ≤ β ^ j :=
  (clock_le_q_pow _ _).trans (pow_le_pow_left₀ (by linarith [(S.c n).k.hq_lo]) (S.q_lt n).le j)

/-- From one stage on, the same for all horizons, the stages are late and the clocks are small. -/
lemma exists_late (hσ : 0 < σ) (hβ : β < 1) {τ : ℝ} (hτ : 0 < τ) :
    ∃ j₀ : ℕ, ∀ n j, j₀ ≤ j → Late (S.z n) j ∧ (S.z n).H.clock j ≤ τ := by
  have hβ0 : 0 < β := by linarith [(S.c 0).k.hq_lo, S.q_lt 0]
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ
  have h2 : Tendsto (fun n : ℕ => (β ^ n) ^ Freedman.aPar) atTop (𝓝 0) := by
    have h := h1.rpow_const (p := Freedman.aPar) (Or.inr Freedman.aPar_pos.le)
    rwa [Real.zero_rpow Freedman.aPar_pos.ne'] at h
  obtain ⟨n₀, h3⟩ := eventually_atTop.1 ((h1.eventually_le_const hτ).and ((h2.eventually_lt_const hσ).and
    (eventually_ge_atTop 1)))
  refine ⟨n₀, fun n j hj => ⟨late_of_pow (h3 j hj).2.2 ?_, (S.clock_le_pow n j).trans (h3 j hj).1⟩⟩
  rw [S.sigma n]
  have hq : 0 < (S.c n).k.q := by linarith [(S.c n).k.hq_lo]
  exact (Real.rpow_le_rpow (pow_pos hq j).le (pow_le_pow_left₀ hq.le (S.q_lt n).le j) Freedman.aPar_pos.le).trans_lt
    (h3 j hj).2.1

/-- **Step approximants of the endpoint entries, uniformly along the sequence.** The first stage `j₀(l)` depends on the path
length only; the error is `N (1 - 1/N)^j`; the number of cells is at most `exp (K (1 + j)^3)`. -/
theorem end_step (hσ : 0 < σ) (hβ : β < 1) : ∃ K : ℝ, ∀ l : ℕ, 1 ≤ l → ∃ j₀ : ℕ, ∀ n j, j₀ ≤ j → j < (S.z n).H.m →
    ∀ (ω : (S.z n).Om) (x y : Torus3D (S.z n).H.L),
      x ∉ maskV (S.z n).P (S.z n).H (coreOfRun _ ((S.R n).geo (S.z n))) (S.R n).fam.c_ord_cut (S.R n).fam.c_clr_cut l
          (fullOmegaFlips ω) ∪
        maskY (S.z n).P (S.z n).H (coreOfRun _ ((S.R n).geo (S.z n))) (S.R n).fam.c_ord_cut (S.R n).fam.c_clr_cut l ω →
      y ∉ maskV (S.z n).P (S.z n).H (coreOfRun _ ((S.R n).geo (S.z n))) (S.R n).fam.c_ord_cut (S.R n).fam.c_clr_cut l
          (fullOmegaFlips ω) ∪
        maskY (S.z n).P (S.z n).H (coreOfRun _ ((S.R n).geo (S.z n))) (S.R n).fam.c_ord_cut (S.R n).fam.c_clr_cut l ω →
      ∃ (C : Finset ℝ) (g : ℝ → ℂ), (C.card : ℝ) ≤ Real.exp (K * (1 + (j : ℝ)) ^ 3) ∧
        (∀ E E', Replay.sameCell C E E' → g E = g E') ∧
        ∀ E ∈ Ioo (S.z n).P.u (S.z n).P.v,
          E ∉ (repairedFinalCuts (S.z n).P (S.z n).H (S.z n).S0 ((S.R n).inp (S.z n)) ω : Set ℝ) → E ∉ C →
          ‖finEnt (S.R n) (S.z n) ω E x y - g E‖ ≤ N * (1 - (N : ℝ)⁻¹) ^ j := by
  have hN := (S.unif 0).N_pos'
  refine ⟨N * (1 + |Real.log (σ ^ 2)| + |Real.log (3 / 4)|) ^ 3, fun l hl => ?_⟩
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hNl : 0 < (N : ℝ)⁻¹ / l := div_pos (inv_pos.2 hN) hl0
  have p1 : 0 < thOrd (N : ℝ)⁻¹ l := Real.rpow_pos_of_pos hNl _
  have p2 : 0 < thClr (N : ℝ)⁻¹ l := Real.rpow_pos_of_pos hNl _
  have m1 : ∀ n, thOrd (N : ℝ)⁻¹ l ≤ thOrd (S.R n).fam.c_ord_cut l := fun n =>
    Real.rpow_le_rpow hNl.le (div_le_div_of_nonneg_right (S.unif n).le_co hl0.le)
      (by have := Freedman.uPar_pos; positivity)
  have m2 : ∀ n, thClr (N : ℝ)⁻¹ l ≤ thClr (S.R n).fam.c_clr_cut l := fun n =>
    Real.rpow_le_rpow hNl.le (div_le_div_of_nonneg_right (S.unif n).le_cc hl0.le)
      (by unfold Freedman.ehPar; norm_num)
  obtain ⟨j₀, hj₀⟩ := S.exists_late hσ hβ (lt_min p1 p2)
  refine ⟨j₀, fun n j hj hjm ω x y hx hy => ?_⟩
  have U := S.unif n
  obtain ⟨C, g, s1, s2, s3⟩ := finEnt_step (S.R n) (S.z n) (U.green _) (S.prec n) (S.mask n) ω hjm (hj₀ n j hj).1
    (fun i hi _ => ⟨((hj₀ n i (hj.trans hi.le)).2.trans (min_le_left _ _)).trans (m1 n),
      ((hj₀ n i (hj.trans hi.le)).2.trans (min_le_right _ _)).trans (m2 n)⟩) hx hy
  have hq : 0 < (S.c n).k.q := by linarith [(S.c n).k.hq_lo]
  refine ⟨C, g, s1.trans (Real.exp_le_exp.2 ?_), s2, fun E hE hc hC => (s3 E hE hc hC).trans ?_⟩
  · rw [S.sigma n]
    refine (cellC_pow σ hσ j ?_).trans ?_
    · have h1 := sigma_sq_le_lambdaSq (S.z n)
      have h0 : σ ^ 2 = (S.z n).σ ^ 2 := by rw [S.sigma n]
      rw [h0]
      exact (mul_le_mul_of_nonneg_right h1 (pow_pos hq (j + 1)).le).trans ((S.z n).H.clock_le_one (j + 1))
    · have h2 : |Real.log (S.c n).k.q| ≤ |Real.log (3 / 4)| := by
        rw [abs_of_neg (Real.log_neg hq (S.c n).k.hq_lt1), abs_of_neg (Real.log_neg (by norm_num) (by norm_num))]
        exact neg_le_neg (Real.log_le_log (by norm_num) (S.c n).k.hq_lo.le)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul U.cellC_le (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by positivity) hN.le
  · exact mul_le_mul U.endC_le (pow_le_pow_left₀ (sumRho_pos _).le U.sumRho_le j) (pow_nonneg (sumRho_pos _).le j) hN.le

end HorSeq

end

end Anderson3D.VarStep
