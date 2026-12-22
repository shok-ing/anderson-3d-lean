import Anderson3D.MsdGood
import Anderson3D.MsdStage
import Anderson3D.MomRunDens
import Anderson3D.MomRunModulus
import Anderson3D.GapAPreGlobal
import Anderson3D.DensHor
import Anderson3D.DensRows

/-!
# The chain bound along the finished run, for the kernel with its diagonal

Moment proof, step 17, joined with the run.

* `fullF st`: `t |A_i| |g_ij|² |A_j|` on the active set, diagonal included. Off the diagonal it is `activeF`; the diagonal of `activeF`
  is zero at coupled sites, the one of `fullF` is `t |r|²`.
* `fullF_symm`, `fullF_diag`, **`fullF_row`**: at a legal boundary with all active sites coupled the rows of `fullF` against `siteP` are at
  most `1 + C_r² t`.
* **`run_chain_full`**: `green_moment_split` for `fullF` at every stage boundary of the run. The Poincaré inequality comes from
  `run_poincare`, the jump inequality from `legal_jump`.
* **`good_seq`**: for one fixed small `σ` there are horizons with final clock to `0` for which the hypotheses of `Rows.exists_good` hold;
  the start stage is late.
-/

namespace Anderson3D.MomRun

open scoped BigOperators
open Finset
open Anderson3D Anderson3D.StageState Anderson3D.GapC Anderson3D.GapCLegal
open AndersonTools TrialUpdates
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamAcc)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep Anderson3D.Buf0
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue

noncomputable section

/-! ## The kernel with its diagonal -/

/-- `t |A_i| |G_ij|² |A_j|` on the active set, diagonal included. -/
def fullF {M : ℕ} [NeZero M] (st : GlobalStageState M) : Matrix {i // i ∈ st.activeSet} {i // i ∈ st.activeSet} ℝ :=
  fun i j => st.t * ‖st.siteA i.1‖ * ‖st.fullRes i.1 j.1‖ ^ 2 * ‖st.siteA j.1‖

lemma fullF_off {M : ℕ} [NeZero M] {st : GlobalStageState M} (ht : 0 ≤ st.t) {x y : {x // x ∈ st.activeSet}} (hxy : x ≠ y) :
    fullF st x y = st.activeF x y := by
  unfold fullF GlobalStageState.activeF GlobalStageState.activeK
  rw [ite_eq_right hxy, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht]

lemma fullF_nn {M : ℕ} [NeZero M] {st : GlobalStageState M} (ht : 0 ≤ st.t) (x y) : 0 ≤ fullF st x y := by
  unfold fullF; positivity

section Legal

variable {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}

lemma legal_t (hleg : LegalStageBoundary P H η st) : 0 < st.t := by rw [hleg.t_eq]; exact H.clock_pos _

lemma three_le_L (H : HorizonConfig P) : 3 ≤ H.L := by have := H.hL_ge8; omega

lemma fullF_symm (hleg : LegalStageBoundary P H η st) (x y) : fullF st x y = fullF st y x := by
  have ht := (legal_t hleg).le
  by_cases h : x = y
  · subst h; rfl
  · rw [fullF_off ht h, fullF_off ht (Ne.symm h)]; exact GapAJoin.activeF_symm (three_le_L H) _ hleg.inv_left x y

lemma fullF_diag (hleg : LegalStageBoundary P H η st) (hcoup : ∀ i ∈ st.activeSet, (st.site i).kind = .coupled) (x) :
    fullF st x x ≤ P.C_r ^ 2 * st.t := by
  have hk : (st.site x.1).kind = .coupled := hcoup x.1 x.2
  have hU := hleg.exact_reset x.1 x.2
  have hrb := (hleg.r_bounds x.1 x.2).2.2
  have e1 : st.siteA x.1 * st.fullRes x.1 x.1 = (st.site x.1).rExact := by
    have hU' : st.siteU x.1 = 0 := hU
    have hAe : st.siteA x.1 = Replay.A_coupled (st.site x.1).a st.t (st.site x.1).rExact := by
      unfold GlobalStageState.siteA; rw [ite_eq_left hk]
    unfold GlobalStageState.siteU at hU'
    rw [ite_eq_left hk] at hU'
    unfold Replay.U_coupled at hU'
    rw [← hAe] at hU'
    exact sub_eq_zero.mp hU'
  have e2 : fullF st x x = st.t * ‖(st.site x.1).rExact‖ ^ 2 := by
    rw [← e1, norm_mul]; unfold fullF; ring
  rw [e2, mul_comm (P.C_r ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hrb 2) (legal_t hleg).le

lemma activeF_row (hleg : LegalStageBoundary P H η st) (i : {x // x ∈ st.activeSet}) :
    ∑ j, st.activeF i j * st.siteP j.1 ≤ st.siteP i.1 := by
  have hp := _root_.Anderson3D.OrdinaryTile.GapAPre.entryPorts (three_le_L H) hleg
  have h := hp.mass i
  have h0 := hp.p_pos i.1 i.2
  refine le_of_mul_le_mul_left ?_ h0
  exact (h.trans (sq _)).le

/-- **The rows of the kernel with its diagonal.** -/
theorem fullF_row (hleg : LegalStageBoundary P H η st) (hcoup : ∀ i ∈ st.activeSet, (st.site i).kind = .coupled)
    (i : {x // x ∈ st.activeSet}) : ∑ j, fullF st i j * st.siteP j.1 ≤ (1 + P.C_r ^ 2 * st.t) * st.siteP i.1 := by
  have hp := _root_.Anderson3D.OrdinaryTile.GapAPre.entryPorts (three_le_L H) hleg
  have e1 : ∑ j, fullF st i j * st.siteP j.1 ≤
      ∑ j, (st.activeF i j * st.siteP j.1 + if j = i then P.C_r ^ 2 * st.t * st.siteP i.1 else 0) :=
    sum_le_sum fun j _ => by
      by_cases h : j = i
      · subst h
        rw [ite_eq_left rfl]
        have g1 := mul_le_mul_of_nonneg_right (fullF_diag hleg hcoup j) (hp.p_pos j.1 j.2).le
        have g2 : 0 ≤ st.activeF j j * st.siteP j.1 := mul_nonneg (norm_nonneg _) (hp.p_pos j.1 j.2).le
        linarith
      · rw [ite_eq_right h, add_zero, fullF_off (legal_t hleg).le (Ne.symm h)]
  refine e1.trans ?_
  rw [sum_add_distrib, sum_ite_eq' univ i, ite_eq_left (mem_univ i)]
  linarith [activeF_row hleg i]

end Legal

lemma jump_diag {V : Type*} [Fintype V] [DecidableEq V] {F F' a : Matrix V V ℝ} {p : V → ℝ} {ε K α : ℝ}
    (hF : ∀ x y, x ≠ y → F' x y = F x y) (ha : ∀ x, a x x = 0)
    (h : Msd.Jump (fun i => p i ^ 2) (Msd.hold F p ε) a K α) : Msd.Jump (fun i => p i ^ 2) (Msd.hold F' p ε) a K α := by
  intro u
  have e : ∀ x y, x ≠ y → Msd.hold F' p ε x y = Msd.hold F p ε x y := fun x y hxy => by
    unfold Msd.hold; rw [hF x y hxy, ite_eq_right hxy, ite_eq_right hxy]
  have e1 : ∑ x, ∑ y, p x ^ 2 * Msd.hold F' p ε x y * (a x y * u x ^ 2) =
      ∑ x, ∑ y, p x ^ 2 * Msd.hold F p ε x y * (a x y * u x ^ 2) :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      by_cases hxy : x = y
      · subst hxy; rw [ha]; ring
      · rw [e x y hxy]
  have e2 : Msd.dirF (fun i => p i ^ 2) (Msd.hold F' p ε) u = Msd.dirF (fun i => p i ^ 2) (Msd.hold F p ε) u := by
    unfold Msd.dirF
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy; rw [sub_self]; ring
    · rw [e x y hxy]
  have h1 := h u
  rw [e2]
  exact e1.le.trans h1


section Run

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}
variable {z : Hz k} {T : StoredData z.I}
variable (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
  (h4 : JoinRow z T) (h5 : SecondNearRow z T)
  (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS)

/-- The constant of `legal_jump` with `c3 = 144`, `Λ = 1`. -/
def KJ (P : ScaleParams) : ℝ :=
  2 * ((P.C_r / P.c_A) ^ 2 + 1) * P.C_broad *
      (2 + 48 * P.c_broad⁻¹ + 384 * P.c_broad⁻¹ * (3 * (1 : ℝ) ^ 2 * (144 * ((P.c_r / P.C_A)⁻¹ ^ 2 + 1)))) +
    256 * P.c_broad⁻¹ * (3 * (1 : ℝ) ^ 2 * (144 * ((P.c_r / P.C_A)⁻¹ ^ 2 + 1)))

/-- The constant does not depend on the disorder or the horizon. -/
lemma KJ_ref (z z' : Hz k) : KJ z.P = KJ z'.P := rfl

/-- **The chain bound at a stage boundary of the run.** -/
theorem run_chain_full (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m) (ht : z.H.clock n ≤ 1 / 1000) {E : ℝ}
    (hE : E ∈ Set.Ioo z.P.u z.P.v) (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω n hn).cuts : Set ℝ))
    (hcoup : ∀ i ∈ ((run3 L h1 h2 h3 h4 h5 G ω n hn).state E).activeSet,
      (((run3 L h1 h2 h3 h4 h5 G ω n hn).state E).site i).kind = .coupled)
    {α R : ℝ} (hα0 : 0 < α) (hα : α ≤ 1) (hαt : 2 * (z.P.C_r ^ 2 * z.H.clock n) ≤ α)
    (hR : 0 < R) (hRb : α / 2 * R ^ 2 * (z.H.clock 0 * z.H.clock n) = 1)
    (hRL : R ≤ z.H.L) {f : Torus3D z.H.L → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfL : ∀ d x, |f (Msd.stp d x) - f x| ≤ 1)
    {m : ℕ} (hm : ∀ x y, |f y - f x| ≤ 2 ^ m * R) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hK : κ * KJ z.P ≤ 1 / 4) (q N : ℕ) :
    let st := (run3 L h1 h2 h3 h4 h5 G ω n hn).state E
    α * ∑ i ∈ range N, (1 - α) ^ i * ∑ x : {x // x ∈ st.activeSet}, ∑ y : {x // x ∈ st.activeSet},
        st.siteP x.1 * ((fullF st) ^ (i + 1)) x y * st.siteP y.1 * |f y.1 - f x.1| ^ (q + 1) ≤
      6 * (2 ^ q * (q + 1).factorial * (4 / κ) ^ (q + 1) *
        (16 / 3 * R ^ (q + 1) * ∑ x : {x // x ∈ st.activeSet}, st.siteP x.1 ^ 2 +
        (m + 1) ^ (q + 2) * (10 / 3 * α⁻¹ * ∑ x : {x // x ∈ st.activeSet}, ∑ y : {x // x ∈ st.activeSet},
          st.siteP x.1 * fullF st x y * st.siteP y.1 * |f y.1 - f x.1| ^ (q + 1)))) := by
  intro st
  have hb0 := ((run3 L h1 h2 h3 h4 h5 G ω n hn).buf.1.1 E hE hc).1.buf
  have hleg := hb0.legal
  have hst : st.t = z.H.clock n := by
    change ((run3 L h1 h2 h3 h4 h5 G ω n hn).state E).t = _
    rw [hleg.t_eq, hb0.stage_eq]
  have hst0 : st.t0 = z.H.clock 0 := hleg.t0_eq
  have hL3 : 3 ≤ z.H.L := (by have := z.H.hL_ge8; omega)
  have hp := _root_.Anderson3D.OrdinaryTile.GapAPre.entryPorts hL3 hleg
  have hbp : 0 < st.t0 * st.t := hp.b_pos
  have ht0 : 0 < st.t := by rw [hst]; exact z.H.clock_pos n
  have hA : st.activeSet.Nonempty := by
    rw [← Finset.card_pos]
    have h := hleg.active_frac
    have h' : 0 < z.H.L ^ 3 := by positivity
    change _ ≤ 2 * st.activeSet.card at h
    omega
  set ε : ℝ := z.P.C_r ^ 2 * z.H.clock n with hεd
  have hε : 0 ≤ ε := mul_nonneg (sq_nonneg _) (z.H.clock_pos n).le
  have hoff : ∀ x y : {x // x ∈ st.activeSet}, x ≠ y → fullF st x y = st.activeF x y := fun x y hxy => fullF_off ht0.le hxy
  have hrow : ∀ i : {x // x ∈ st.activeSet}, ∑ j, st.activeF i j * st.siteP j.1 ≤ (1 + ε) * st.siteP i.1 := fun i =>
    (activeF_row hleg i).trans (by nlinarith [hp.p_pos i.1 i.2, mul_nonneg hε (hp.p_pos i.1 i.2).le])
  have hrow' : ∀ i : {x // x ∈ st.activeSet}, ∑ j, fullF st i j * st.siteP j.1 ≤ (1 + ε) * st.siteP i.1 := fun i => by
    have h := fullF_row hleg hcoup i
    rwa [hst] at h
  have hRt : 1 ≤ R ^ 2 * z.H.clock n := by
    have g0 := z.H.clock_le_one 0
    have g1 := z.H.clock_pos 0
    have g2 := z.H.clock_pos n
    have g3 : 0 ≤ R ^ 2 * z.H.clock n := by positivity
    have g4 : α / 2 * z.H.clock 0 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right g4 g3]
  have hJ := Msd.legal_jump hleg hL3 hA hbp hε (by linarith) z.P.hcr_pos z.P.hcA_pos z.P.hcbroad_pos
    (z.P.hcbroad_pos.trans_le z.P.hcbroad_le) hrow (α := α / 2) (R := R) (Λ := 1) (c3 := 144) (by linarith) (by linarith) hR
    (by change α / 2 * R ^ 2 * (st.t0 * st.t) = 1; rw [hst, hst0]; exact hRb) (by norm_num) hf0 hfL
    (fun v => MomRun.run_poincare L h1 h2 h3 h4 h5 G ω n hn ht hE hc hR.le hRt hRL v)
  have hK0 : 0 ≤ KJ z.P := by
    have e1 := z.P.hcbroad_pos
    have e2 := z.P.hcbroad_pos.trans_le z.P.hcbroad_le
    unfold KJ; positivity
  have hJ' := jump_diag (F' := fullF st) hoff (fun x => by simp) hJ
  exact Msd.green_moment_split (fullF_nn ht0.le) (fullF_symm hleg)
    (fun i => hp.p_pos i.1 i.2) hε hrow' (f := fun x => f x.1) (len := fun x y => |f y.1 - f x.1|)
    (fun _ _ => abs_nonneg _) (fun _ _ => abs_sub_comm _ _) (fun _ => by simp) (fun _ _ => le_rfl)
    hR hα0 hα hαt hJ' hK0 hκ hκ1 hK (fun x y => hm x.1 y.1) q N

end Run

/-! ## Horizons -/

section Seq

open Set Filter Topology
open Anderson3D.Multiscale Anderson3D.Msd
open Anderson3D.Multiscale.MasterRepair (coreOfRun)
open Anderson3D.FullAssemblyRepaired3

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

lemma late_start (z : Hz k) {σ : ℝ} (hs : z.σ = σ) {j : ℕ} (hj : z.H.zClock z.H.m / 100 ≤ z.H.zClock j)
    (h1 : (z.H.clock z.H.m) ^ (1 / 100 : ℝ) < σ ^ 2)
    (h2 : ((z.H.clock z.H.m) ^ (1 / 100 : ℝ)) ^ Freedman.aPar < σ) : Late z j := by
  subst hs
  have hc := clock_late hj le_rfl
  refine ⟨?_, ?_⟩
  · by_contra h
    have h0 : j = 0 := by omega
    subst h0
    have e : z.σ ^ 2 ≤ z.H.clock 0 := by
      have h3 := sigma_sq_le_lambdaSq z
      unfold HorizonConfig.clock Replay.clockM
      rw [pow_zero, mul_one]; exact h3
    linarith
  · have hl : z.σ ≤ z.H.lam := Real.le_sqrt_of_sq_le (sigma_sq_le_lambdaSq z)
    refine lt_of_le_of_lt ?_ (h2.trans_le hl)
    exact Real.rpow_le_rpow (z.H.clock_pos j).le hc (by unfold Freedman.aPar; norm_num)

/-- **One `σ`, horizons to infinity**: the bad event is unlikely and the start stage is late. -/
theorem good_seq (R : Rows k) (kf : Factor) : ∃ σ₁ C : ℝ, 0 < σ₁ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₁ → ∃ zs : ℕ → Hz k,
    (∀ m, (zs m).σ = σ) ∧ Tendsto (fun m => (zs m).H.clock (zs m).H.m) atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, ∃ j₀ r : ℕ, j₀ ≤ (zs m).H.J_clear ∧ Late (zs m) j₀ ∧
      (fullP (coreOfRun (R.inp (zs m)) (R.geo (zs m)))).eventProb (badEv (coreOfRun (R.inp (zs m)) (R.geo (zs m))) j₀ r) ≤
          C * ((zs m).H.clock (zs m).H.m) ^ (9000 : ℝ) := by
  obtain ⟨t₀, C, ht, hC, h⟩ := Rows.exists_good R
  obtain ⟨σ₁, hσ₁, hz⟩ := exists_horizons k ht kf
  refine ⟨σ₁, C, hσ₁, fun σ h0 h1 => ?_⟩
  obtain ⟨zs, e1, e2, -, -, e5, -, e7⟩ := hz σ h0 h1
  refine ⟨zs, e1, e7, ?_⟩
  have l1 : Tendsto (fun m => ((zs m).H.clock (zs m).H.m) ^ (1 / 100 : ℝ)) atTop (𝓝 0) := by
    have := e7.rpow_const (p := (1 / 100 : ℝ)) (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at this
  have ha0 : 0 < Freedman.aPar := by unfold Freedman.aPar; norm_num
  have l2 : Tendsto (fun m => (((zs m).H.clock (zs m).H.m) ^ (1 / 100 : ℝ)) ^ Freedman.aPar) atTop (𝓝 0) := by
    have := l1.rpow_const (p := Freedman.aPar) (Or.inr ha0.le)
    rwa [Real.zero_rpow ha0.ne'] at this
  filter_upwards [l1.eventually_lt_const (show (0 : ℝ) < σ ^ 2 by positivity), l2.eventually_lt_const h0] with m g1 g2
  obtain ⟨j, j1, j2, -⟩ := exists_start (zs m)
  refine ⟨j, ⌈((zs m).H.clock (zs m).H.m) ^ (-(1 / 12) : ℝ)⌉₊, j1,
    late_start (zs m) (e1 m) j2 g1 g2, ?_⟩
  exact (h (zs m) (e2 m) (e5 m) j _ j1 j2 (Nat.le_ceil _)).1

end Seq

end

end Anderson3D.MomRun
