import Anderson3D.DiffuBnd
import Anderson3D.DiffuDetLim

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: constants of a good run, plane waves on the grid, bounds of the frozen coefficient

* `Ctx`: the interface with its constants fixed (and `C > 0`).
* `exists_phase`: for every rescaled frequency there are grid plane waves that converge to it.
* `kap_upper`, `kap_lower`: `|k|² / (8 θ C) ≤ κ_s(k) ≤ |k|² / (c θ)`, uniformly in the stage.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ComplexConjugate Matrix

noncomputable section

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ : ℕ → ℝ}

/-- The part of the interface used for homogenization, with fixed constants. -/
structure Ctx (R : RunData σ u v) (c C θ : ℝ) (e δ : ℕ → ℝ) : Prop where
  bs : R.Basic
  rc : R.Records c C e
  en : R.Energy c C θ e
  pr : R.Prefix δ
  c0 : 0 < c
  C0 : 0 < C
  θ0 : 0 < θ
  e0 : ∀ j, 0 ≤ e j
  e4 : ∀ j, e j ≤ 1 / 4
  es : Summable e

lemma Records.mono {C' : ℝ} (hR : R.Records c C e) (h : C ≤ C') : R.Records c C' e where
  supp := hR.supp
  bounds n j hj z hz x hx := by
    obtain ⟨h1, h2, h3, h4⟩ := hR.bounds n j hj z hz x hx
    exact ⟨h1, h2.trans h, h3, h4.trans h⟩
  anti := hR.anti
  dense := hR.dense
  symm := hR.symm
  ward := hR.ward
  reset := hR.reset
  p_step := hR.p_step
  K_small := hR.K_small

lemma Energy.mono {C' : ℝ} (hB : R.Basic) (hE : R.Energy c C θ e) (hθ : 0 < θ) (h : C ≤ C') : R.Energy c C' θ e where
  broad n j hj z hz f hf := by
    obtain ⟨h1, h2⟩ := hE.broad n j hj z hz f hf
    refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right h ?_)⟩
    have := mul_nonneg (mul_nonneg hθ.le (hB.t_pos n j).le) (invLap_nn f)
    have : 0 ≤ Traces.vecNormSq f := by unfold Traces.vecNormSq; positivity
    linarith
  affine := hE.affine

lemma Endpoint.mono {C' : ℝ} {pr : ℕ → ℝ} (hE : R.Endpoint C pr) (h : C ≤ C') : R.Endpoint C' pr where
  W_supp := hE.W_supp
  W_im := hE.W_im
  W_le n z hz x := (hE.W_le n z hz x).trans h
  inverse := hE.inverse
  paths := hE.paths
  U_small := hE.U_small
  pr_lim := hE.pr_lim

lemma ctx_of_good (h : R.Good) : ∃ (c C θ : ℝ) (e δ pr : ℕ → ℝ), R.Ctx c C θ e δ ∧ R.Rows e ∧ R.Endpoint C pr := by
  obtain ⟨c, C, θ, e, δ, pr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h.exists_consts
  have hC : C ≤ max C 1 := le_max_left _ _
  exact ⟨c, max C 1, θ, e, δ, pr, ⟨h.basic, h6.mono hC, h7.mono h.basic h2 hC, h9, h1, lt_of_lt_of_le one_pos (le_max_right _ _), h2, h3, h4, h5⟩,
    h8, h10.mono hC⟩

/-- Asymptotic plane wave along the full sequence. -/
structure PhaseT (R : RunData σ u v) (k : Fin 3 → ℝ) (ψ : ∀ n, Torus3D (R.L n) → ℂ) (ep : ℕ → Site3D → ℂ) : Prop where
  norm_one : ∀ n x, ‖ψ n x‖ = 1
  shift : ∀ n x u, ψ n (x + projTorus (R.L n) u) = ep n u * ψ n x
  lim : ∀ u, Tendsto (fun n => (((√(R.T n))⁻¹ : ℝ) : ℂ) * (ep n u - 1)) atTop (𝓝 (Complex.I * dotp k u))

lemma PhaseT.ultra {k : Fin 3 → ℝ} {ψ : ∀ n, Torus3D (R.L n) → ℂ} {ep : ℕ → Site3D → ℂ} (h : R.PhaseT k ψ ep) {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : Phase 𝒰 R.L R.T k ψ ep := ⟨h.norm_one, h.shift, fun u => (h.lim u).mono_left h𝒰⟩

/-! ### Grid frequencies -/

/-- Grid frequency next to `√T k`. -/
def grid (L : ℕ) (T : ℝ) (k : Fin 3 → ℝ) (d : Fin 3) : ℝ := 2 * Real.pi * (round (L * √T * k d / (2 * Real.pi)) : ℤ) / L

omit R in
lemma grid_dist (L : ℕ) [NeZero L] {T : ℝ} (hT : 0 < T) (k : Fin 3 → ℝ) (d : Fin 3) : |(√T)⁻¹ * grid L T k d - k d| ≤ Real.pi * (L * √T)⁻¹ := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hs := Real.sqrt_pos.2 hT
  have h1 := abs_sub_round (L * √T * k d / (2 * Real.pi))
  have e : (√T)⁻¹ * grid L T k d - k d = -(2 * Real.pi * (L * √T)⁻¹) * (L * √T * k d / (2 * Real.pi) - (round (L * √T * k d / (2 * Real.pi)) : ℤ)) := by
    rw [grid]; have := Real.pi_pos; field_simp; ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by have := Real.pi_pos; positivity)]
  calc _ ≤ 2 * Real.pi * (L * √T)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left h1 (by have := Real.pi_pos; positivity)
    _ = _ := by ring

omit R in
lemma pw_grid (L : ℕ) [NeZero L] (T : ℝ) (k : Fin 3 → ℝ) {a b : Site3D} (h : projTorus L a = projTorus L b) : pw (grid L T k) a = pw (grid L T k) b := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have h1 : ∀ d, ∃ m : ℤ, a d = b d + L * m := fun d => by
    have h2 : ((a d : ℤ) : ZMod L) = ((b d : ℤ) : ZMod L) := congrFun h d
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2.symm
    exact ⟨m, by linarith⟩
  choose m hm using h1
  have h2 : a = b + fun d => (L : ℤ) * m d := funext hm
  rw [h2, pw_add]
  have h3 : dotp (grid L T k) (fun d => (L : ℤ) * m d) = ((∑ d, round (L * √T * k d / (2 * Real.pi)) * m d : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [dotp, grid]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    field_simp
  have h4 : pw (grid L T k) (fun d => (L : ℤ) * m d) = 1 := by
    rw [pw, h3]
    generalize (∑ d, round (L * √T * k d / (2 * Real.pi)) * m d) = N
    rw [← Complex.exp_int_mul_two_pi_mul_I N]; congr 1; push_cast; ring
  rw [h4, mul_one]

/-- Grid plane wave. -/
def gw (L : ℕ) (T : ℝ) (k : Fin 3 → ℝ) (x : Torus3D L) : ℂ := pw (grid L T k) (torusRep L x)

lemma T_pos (hB : R.Basic) (n : ℕ) : 0 < R.T n := hB.t_pos n _

lemma LT_lim (hB : R.Basic) : Tendsto (fun n => (R.L n : ℝ) * √(R.T n)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ hB.L_big
  filter_upwards [hB.T_lim.eventually (gt_mem_nhds one_pos)] with n hn
  have hT := T_pos hB n
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (Nat.cast_nonneg _)
  rw [← pow_mul]
  exact (pow_le_pow_of_le_one hT.le hn.le (show 1 ≤ 4 * 2 by norm_num)).trans (pow_one _).le

/-- **Grid plane waves with converging rescaled frequencies.** -/
theorem phase_seq (hB : R.Basic) {κ : ℕ → Fin 3 → ℝ} {k : Fin 3 → ℝ} (hκ : Tendsto κ atTop (𝓝 k)) :
    R.PhaseT k (fun n => gw (R.L n) (R.T n) (κ n)) fun n u => pw (grid (R.L n) (R.T n) (κ n)) u where
  norm_one n x := norm_pw _ _
  shift n x u := by
    rw [gw, gw, ← pw_add]
    refine pw_grid _ _ _ ?_
    rw [projTorus_torusRep, projTorus_add', projTorus_torusRep, add_comm]
  lim u := by
    have h1 : ∀ d, Tendsto (fun n => (√(R.T n))⁻¹ * grid (R.L n) (R.T n) (κ n) d) atTop (𝓝 (k d)) := fun d => by
      have q1 : Tendsto (fun n => (√(R.T n))⁻¹ * grid (R.L n) (R.T n) (κ n) d - κ n d) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n => grid_dist (R.L n) (T_pos hB n) (κ n) d) ?_
        have := (tendsto_inv_atTop_zero.comp (LT_lim hB)).const_mul Real.pi
        rwa [mul_zero] at this
      have q2 := q1.add (((continuous_apply d).tendsto k).comp hκ)
      rw [zero_add] at q2
      exact q2.congr fun n => by simp
    have h2 : Tendsto (fun n => (√(R.T n))⁻¹ * dotp (grid (R.L n) (R.T n) (κ n)) u) atTop (𝓝 (dotp k u)) := by
      simp only [dotp, Finset.mul_sum, ← mul_assoc]
      exact tendsto_finsetSum _ fun d _ => (h1 d).mul_const _
    have hs : Tendsto (fun n => √(R.T n)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hB.T_lim
      rwa [Real.sqrt_zero] at this
    have h3 : Tendsto (fun n => dotp (grid (R.L n) (R.T n) (κ n)) u) atTop (𝓝 0) := by
      have := hs.mul h2
      rw [zero_mul] at this
      refine this.congr fun n => ?_
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 (T_pos hB n)).ne', one_mul]
    have h4 : Tendsto (fun n => Complex.I * (((√(R.T n))⁻¹ * dotp (grid (R.L n) (R.T n) (κ n)) u : ℝ) : ℂ)) atTop (𝓝 (Complex.I * dotp k u)) :=
      ((Complex.continuous_ofReal.tendsto _).comp h2).const_mul _
    refine h4.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (g := fun n => |(√(R.T n))⁻¹ * dotp (grid (R.L n) (R.T n) (κ n)) u| *
      |dotp (grid (R.L n) (R.T n) (κ n)) u|) ?_ ?_)
    · have h3' : Tendsto (fun n => |dotp (grid (R.L n) (R.T n) (κ n)) u|) atTop (𝓝 0) := by have := h3.abs; rwa [abs_zero] at this
      filter_upwards [h3'.eventually (gt_mem_nhds one_pos)] with n hn
      set α := dotp (grid (R.L n) (R.T n) (κ n)) u with hα
      have h5 : ‖(α : ℂ) * Complex.I‖ = |α| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h6 := Complex.norm_exp_sub_one_sub_id_le (x := (α : ℂ) * Complex.I) (by rw [h5]; exact hn.le)
      rw [h5] at h6
      have e : Complex.I * (((√(R.T n))⁻¹ * α : ℝ) : ℂ) - (((√(R.T n))⁻¹ : ℝ) : ℂ) * (pw (grid (R.L n) (R.T n) (κ n)) u - 1) =
          -((((√(R.T n))⁻¹ : ℝ) : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) - 1 - (α : ℂ) * Complex.I)) := by
        rw [pw, ← hα]; push_cast; ring
      rw [dist_eq_norm, e, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
    · have := h2.abs.mul h3.abs
      rwa [abs_zero, mul_zero] at this

/-- **Every rescaled frequency is reached by grid plane waves.** -/
theorem exists_phase (hB : R.Basic) (k : Fin 3 → ℝ) :
    R.PhaseT k (fun n => gw (R.L n) (R.T n) k) fun n u => pw (grid (R.L n) (R.T n) k) u := phase_seq hB tendsto_const_nhds

variable {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {z : R.Ω × ℝ} (hzS : ∀ᶠ n in 𝒰, z ∈ R.S n) (h : R.Ctx c C θ e δ)
  [IsMarkovKernel R.law] (hX : EnvSeq (R.law z.2) 𝒰 R.L (fun n => R.X n z.1 z.2))
  {k : Fin 3 → ℝ} {ψ : ∀ n, Torus3D (R.L n) → ℂ} {ep : ℕ → Site3D → ℂ}

include h𝒰 hzS h hX in
/-- **Upper bound of the frozen coefficient.** -/
theorem kap_upper (hψ : Phase 𝒰 R.L R.T k ψ ep) (s : ℕ) (F : Finset Site3D) :
    c * θ * kap hX.law F (R.cS s) k ≤ ∑ j, k j ^ 2 := by
  have hT0 : Tendsto R.T 𝒰 (𝓝 0) := h.bs.T_lim.mono_left h𝒰
  have hτ := h.bs.τ_pos s
  have h1 := trial_grad hX hψ F (R.cS s) (T_pos h.bs) hT0 0
  have hts : Tendsto (fun n => (R.t n s / R.τ s) ^ 2) 𝒰 (𝓝 1) := by
    have := (((h.bs.t_lim s).mono_left h𝒰).div_const (R.τ s)).pow 2
    rwa [div_self hτ.ne', one_pow] at this
  have h2 := (hts.mul h1).const_mul (c * θ)
  rw [one_mul] at h2
  have hk : ∀ j, Tendsto (fun n => ‖(((√(R.T n))⁻¹ : ℝ) : ℂ) * (ep n (bv j) - 1)‖ ^ 2) 𝒰 (𝓝 (k j ^ 2)) := fun j => by
    have h1 := (hψ.lim (bv j)).norm.pow 2
    have h2 : dotp k (bv j) = k j := by simp [dotp, bv, Pi.single_apply]
    rw [h2] at h1
    simpa using h1
  have h3 := tendsto_finsetSum Finset.univ fun j _ => hk j
  refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (mul_pos h.c0 h.θ0).le) (le_of_tendsto_of_tendsto h2 h3 ?_)
  filter_upwards [ev_marks h.bs h.rc h.pr h.c0 h𝒰 hzS s] with n ⟨hz, hsM, hM⟩
  have hT := T_pos h.bs n
  have hts := h.bs.t_pos n s
  have hN : (0 : ℝ) < (R.L n : ℝ) ^ 3 := by have := NeZero.pos (R.L n); positivity
  set w := trial (R.T n) (R.X n z.1 z.2) (ψ n) 1 0 with hw
  have hwψ : w = ψ n := by funext x; simp [hw, trial]
  have h4 := hM.grad_lower h.c0 hτ hts hT F w
  have h5 := dir_le_grad (r := R.st n s z.1 z.2) (t := R.t n s) (c := c) (b := θ * R.t n s) hts.le (st_symm h.rc hsM hz) (st_d_nonneg h.rc h.c0 hsM hz)
    (fun x hx => (h.rc.supp n s hsM z hz x hx).2.1) h.c0 (mul_pos h.θ0 hts) (fun f hf => by
      refine le_trans ?_ (h.en.broad n s hsM z hz f hf).1
      have : 0 ≤ Traces.vecNormSq f := by unfold Traces.vecNormSq; positivity
      have := mul_nonneg h.c0.le this
      linarith) w
  have h6 : torusGradNormSq (R.L n) w = (R.L n : ℝ) ^ 3 * ∑ j, ‖ep n (bv j) - 1‖ ^ 2 := by
    have : ∀ (x : Torus3D (R.L n)) (j : Fin 3), ‖w (x + torusBasis (R.L n) j) - w x‖ ^ 2 = ‖ep n (bv j) - 1‖ ^ 2 := fun x j => by
      rw [hwψ, ← projTorus_bv, hψ.shift, ← sub_one_mul, norm_mul, hψ.norm_one, mul_one]
    rw [torusGradNormSq]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    simp [Torus3D, ZMod.card]
  have h7 : ∀ j, ‖(((√(R.T n))⁻¹ : ℝ) : ℂ) * (ep n (bv j) - 1)‖ ^ 2 = (R.T n)⁻¹ * ‖ep n (bv j) - 1‖ ^ 2 := fun j => by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hT.le]
  simp only [h7, ← Finset.mul_sum]
  rw [h6] at h5
  have hcθ := mul_pos h.c0 h.θ0
  have h8 := mul_le_mul_of_nonneg_left h4 hcθ.le
  have h9 := mul_le_mul_of_nonneg_left h5 (inv_pos.2 hT).le
  have e1 : c * θ * ((R.T n / R.t n s)⁻¹ * (R.st n s z.1 z.2).dir (R.t n s) w) = (R.T n)⁻¹ * (c * (θ * R.t n s) * (R.st n s z.1 z.2).dir (R.t n s) w) := by
    field_simp
  rw [e1] at h8
  have h10 := h8.trans h9
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (h10.trans (le_of_eq ?_))) hN
  · change _ = c * θ * ((R.t n s / R.τ s) ^ 2 * ((R.L n : ℝ) ^ 3 * GF' (R.T n) (R.X n z.1 z.2) F (R.cS s) w)); ring
  · ring

include h𝒰 hzS h hX in
/-- **Lower bound of the frozen coefficient.** -/
theorem kap_lower (hψ : Phase 𝒰 R.L R.T k ψ ep) {s : ℕ} {ε₀ : ℝ} (hε1 : ε₀ ≤ 1 / 4) {F : Finset Site3D} (hF : R.Trunc C θ s ε₀ F) :
    ∑ j, k j ^ 2 ≤ 8 * θ * C * kap hX.law F (R.cS s) k := by
  obtain ⟨r, bt, δF, hδF, hcov, hbt, hFt, hκ⟩ := hF.ex
  have hτ := h.bs.τ_pos s
  have hC := h.C0
  have hθ := h.θ0
  have hc := h.c0
  have hT0 : Tendsto R.T 𝒰 (𝓝 0) := h.bs.T_lim.mono_left h𝒰
  have hts : Tendsto (fun n => R.t n s) 𝒰 (𝓝 (R.τ s)) := (h.bs.t_lim s).mono_left h𝒰
  have hbθ : 0 < 2 * θ * R.τ s := by positivity
  have hKe := Kext_nonneg r hbθ hC
  have hκ0 := kap_nonneg hX.law F (R.cS s) k
  set κ := kap hX.law F (R.cS s) k with hκd
  suffices H : ∀ ε > 0, ∑ j, k j ^ 2 ≤ 8 * θ * C * (κ + 2 * ε) by
    refine le_of_forall_pos_le_add fun η hη => ?_
    refine (H (η / (16 * θ * C)) (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  intro ε hε
  obtain ⟨φ, hφ⟩ := exists_corrector hX.law F (R.cS s) k (Real.sqrt_pos.2 hε)
  have hφ' : ‖defc hX.law F (R.cS s) k φ‖ ^ 2 < ε := by
    have := pow_lt_pow_left₀ hφ (norm_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt hε.le] at this
  set w : ∀ n, Torus3D (R.L n) → ℂ := fun n => trial (R.T n) (R.X n z.1 z.2) (ψ n) 1 φ with hw
  have h1 := trial_grad hX hψ F (R.cS s) (T_pos h.bs) hT0 φ
  have h2 := h1.eventually (gt_mem_nhds (show κ + ‖defc hX.law F (R.cS s) k φ‖ ^ 2 < κ + 2 * ε by linarith))
  have hsm : Tendsto (fun n => √(R.T n) * ‖φ‖) 𝒰 (𝓝 0) := by
    have := (((Real.continuous_sqrt.tendsto 0).comp hT0).mul_const ‖φ‖)
    rwa [Real.sqrt_zero, zero_mul] at this
  have hsm1 := hsm.eventually (gt_mem_nhds one_pos)
  have ht1 : ∀ᶠ n in 𝒰, R.t n s < 11 / 10 * R.τ s := hts.eventually (gt_mem_nhds (by linarith))
  have ht2 : ∀ᶠ n in 𝒰, R.τ s / 2 < R.t n s := hts.eventually (lt_mem_nhds (by linarith))
  have hwψ : ∀ n x, ‖w n x - ψ n x‖ ≤ √(R.T n) * ‖φ‖ := fun n x => by
    have e1 : w n x - ψ n x = ψ n x * (Complex.I * (√(R.T n) : ℝ) * φ (R.X n z.1 z.2 x)) := by rw [hw]; simp only [trial]; ring
    rw [e1, norm_mul, hψ.norm_one, one_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (Real.sqrt_nonneg _)
  -- the slowly varying field
  set Z : ℝ := 4 / R.τ s * (κ + 2 * ε) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hex : ∀ n, ∃ v' : Torus3D (R.L n) → ℂ, (∀ x, ‖v' x‖ ≤ 4) ∧
      ((z ∈ R.S n ∧ s ≤ R.M n ∧ MarkRec (R.st n s z.1 z.2) (R.X n z.1 z.2) (R.mD s) (R.mA s) (R.md s) (R.mg s) c C) →
        (∀ z ∈ R.S n, ∀ x, ∃ w : Site3D, siteNorm w ≤ r ∧ x + projTorus (R.L n) w ∈ (R.st n s z.1 z.2).D) →
        GF' (R.T n) (R.X n z.1 z.2) F (R.cS s) (w n) < κ + 2 * ε → √(R.T n) * ‖φ‖ < 1 → R.t n s < 11 / 10 * R.τ s → R.τ s / 2 < R.t n s →
        ∑ x ∈ (R.st n s z.1 z.2).D, ‖w n x - v' x‖ ^ 2 + (2 * θ * R.τ s)⁻¹ * torusGradNormSq (R.L n) v' ≤ C * ((R.L n : ℝ) ^ 3 * (Z * R.T n))) := fun n => by
    by_cases hev : (z ∈ R.S n ∧ s ≤ R.M n ∧ MarkRec (R.st n s z.1 z.2) (R.X n z.1 z.2) (R.mD s) (R.mA s) (R.md s) (R.mg s) c C) ∧
        (∀ z ∈ R.S n, ∀ x, ∃ w : Site3D, siteNorm w ≤ r ∧ x + projTorus (R.L n) w ∈ (R.st n s z.1 z.2).D) ∧
        GF' (R.T n) (R.X n z.1 z.2) F (R.cS s) (w n) < κ + 2 * ε ∧ √(R.T n) * ‖φ‖ < 1 ∧ R.t n s < 11 / 10 * R.τ s ∧ R.τ s / 2 < R.t n s
    swap
    · exact ⟨0, fun x => by simp, fun a1 a2 a3 a4 a5 a6 => absurd ⟨a1, a2, a3, a4, a5, a6⟩ hev⟩
    obtain ⟨⟨hz, hsM, hM⟩, a2, a3, a4, a5, a6⟩ := hev
    have hT := T_pos h.bs n
    have htsp := h.bs.t_pos n s
    have hN : (0 : ℝ) < (R.L n : ℝ) ^ 3 := by have := NeZero.pos (R.L n); positivity
    have hhom : ∀ (a : ℝ) f, (R.st n s z.1 z.2).dir (R.t n s) (fun i => (a : ℂ) * f i) = a ^ 2 * (R.st n s z.1 z.2).dir (R.t n s) f :=
      fun a f => by rw [dir_eq, gE_smul]
    have hbd : ∀ f : Torus3D (R.L n) → ℂ, (∀ i, i ∉ (R.st n s z.1 z.2).D → f i = 0) → ∑ i, f i = 0 → DBdd ((R.st n s z.1 z.2).dir (R.t n s)) f :=
      fun f h1 h2 => inv_bdd h.bs h.rc h.en hc hθ hsM hz ⟨h1, h2⟩
    have hup : ∀ f : Torus3D (R.L n) → ℂ, (∀ i, i ∉ (R.st n s z.1 z.2).D → f i = 0) → ∑ i, f i = 0 →
        SweepCommit.dualForm ((R.st n s z.1 z.2).dir (R.t n s)) f ≤ C * (Traces.vecNormSq f + 2 * θ * R.τ s * torusInvLap (R.L n) f) :=
      fun f h1 h2 => (h.en.broad n s hsM z hz f ⟨h1, h2⟩).2.trans (mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_right (by nlinarith) (invLap_nn f)) _) hC.le)
    obtain ⟨g, hg1, -, hg3⟩ := exists_ext hbθ hC _ hhom hbd hup (a2 z hz) (w n)
    have hD : (R.st n s z.1 z.2).D.Nonempty := let ⟨_, _, h⟩ := a2 z hz 0; ⟨_, h⟩
    obtain ⟨v₀, hv0⟩ := exists_split hD hbθ hC _ hhom hbd hup (w n)
    have h3 := hM.grad_upper hc hC hτ htsp hT hbt hFt hg1 hg3
    -- size of the form
    have hdn : 0 ≤ (R.T n / R.t n s)⁻¹ * (R.st n s z.1 z.2).dir (R.t n s) (w n) := by
      rw [dir_eq]; exact mul_nonneg (by positivity) (gE_nonneg (dw_nonneg htsp.le (hM.d_nn hc)) _)
    have h4 : 3 / 4 ≤ 1 - R.t n s * C ^ 2 * δF * Kext r (2 * θ * R.τ s) C / 2 := by
      have q1 : 0 ≤ C ^ 2 * δF * Kext r (2 * θ * R.τ s) C := by positivity
      nlinarith
    have h5 : (R.t n s / R.τ s) ^ 2 ≤ 5 / 4 := by
      have : R.t n s / R.τ s ≤ 11 / 10 := by rw [div_le_iff₀ hτ]; exact a5.le
      have h0 : 0 ≤ R.t n s / R.τ s := by positivity
      nlinarith
    have hG0 : 0 ≤ GF' (R.T n) (R.X n z.1 z.2) F (R.cS s) (w n) := Finset.sum_nonneg fun u _ => avg_nonneg fun x => sq_nonneg _
    have h6 : (R.T n / R.t n s)⁻¹ * (R.st n s z.1 z.2).dir (R.t n s) (w n) ≤ 2 * ((R.L n : ℝ) ^ 3 * (κ + 2 * ε)) := by
      have q1 := (mul_le_mul_of_nonneg_right h4 hdn).trans h3
      have q2 : (R.t n s / R.τ s) ^ 2 * ((R.L n : ℝ) ^ 3 * GF' (R.T n) (R.X n z.1 z.2) F (R.cS s) (w n)) ≤ 5 / 4 * ((R.L n : ℝ) ^ 3 * (κ + 2 * ε)) :=
        mul_le_mul h5 (mul_le_mul_of_nonneg_left a3.le hN.le) (by positivity) (by norm_num)
      have q3 : 0 ≤ (R.L n : ℝ) ^ 3 * (κ + 2 * ε) := by positivity
      have q4 := q1.trans q2
      linarith
    have h7 : (R.st n s z.1 z.2).dir (R.t n s) (w n) ≤ (R.L n : ℝ) ^ 3 * (Z * R.T n) := by
      rw [inv_mul_le_iff₀ (by positivity)] at h6
      refine h6.trans ?_
      have q1 : R.T n / R.t n s ≤ 2 / R.τ s * R.T n := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ htsp hτ]; nlinarith
      calc _ ≤ 2 / R.τ s * R.T n * (2 * ((R.L n : ℝ) ^ 3 * (κ + 2 * ε))) := mul_le_mul_of_nonneg_right q1 (by positivity)
        _ = _ := by rw [hZ]; ring
    have hwb : ∀ x, ‖w n x‖ ≤ 2 := fun x => by
      have := norm_le_norm_add_norm_sub' (w n x) (ψ n x)
      rw [hψ.norm_one] at this
      linarith [hwψ n x]
    have hcw : ∀ x, clamp 2 (w n x) = w n x := fun x =>
      clamp_of_mem ((Complex.abs_re_le_norm _).trans (hwb x)) ((Complex.abs_im_le_norm _).trans (hwb x))
    refine ⟨fun x => clamp 2 (v₀ x), fun x => ?_, fun _ _ _ _ _ _ => ?_⟩
    · obtain ⟨q1, q2⟩ := clamp_mem (show (0 : ℝ) ≤ 2 by norm_num) (v₀ x)
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    · refine le_trans (add_le_add (Finset.sum_le_sum fun x _ => ?_) (mul_le_mul_of_nonneg_left ?_ (by positivity)))
        (hv0.trans (mul_le_mul_of_nonneg_left h7 hC.le))
      · have q := norm_clamp_sub 2 (w n x) (v₀ x)
        rwa [hcw] at q
      · unfold torusGradNormSq
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => norm_clamp_sub 2 _ _
  choose v' hv1 hv2 using hex
  have hev : ∀ᶠ n in 𝒰, MarkRec (R.st n s z.1 z.2) (R.X n z.1 z.2) (R.mD s) (R.mA s) (R.md s) (R.mg s) c C ∧
      ∑ x ∈ (R.st n s z.1 z.2).D, ‖w n x - v' n x‖ ^ 2 + (2 * θ * R.τ s)⁻¹ * torusGradNormSq (R.L n) (v' n) ≤ C * ((R.L n : ℝ) ^ 3 * (Z * R.T n)) := by
    filter_upwards [ev_marks h.bs h.rc h.pr h.c0 h𝒰 hzS s, h𝒰 hcov, h2, hsm1, ht1, ht2] with n a1 a2 a3 a4 a5 a6
    exact ⟨a1.2.2, hv2 n a1 a2 a3 a4 a5 a6⟩
  have hPc : 0 < C / c := by positivity
  -- conclusion
  refine grad_low hX hψ (T_pos h.bs) hT0 (p := (R.pS hc s) ^ 2) (w := v') (A := 4) ?_ (by norm_num) hv1 ?_ ?_
  · have := mass_low h.bs h.rc h.pr hc h𝒰 hzS hX s
    have q : 0 < (c / C) ^ 2 * c := by positivity
    exact (lt_of_lt_of_le q this).ne'
  · have hlim : Tendsto (fun n => (C / c) ^ 4 * (2 * (C * (Z * R.T n)) + 2 * (√(R.T n) * ‖φ‖) ^ 2)) 𝒰 (𝓝 0) := by
      have := ((((hT0.const_mul Z).const_mul C).const_mul 2).add ((hsm.pow 2).const_mul 2)).const_mul ((C / c) ^ 4)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun n => avg_nonneg fun x => sq_nonneg _) ?_
    filter_upwards [hev, ev_marks h.bs h.rc h.pr h.c0 h𝒰 hzS s] with n ⟨hM, hn⟩ ⟨hz, hsM, _⟩
    have hN : (0 : ℝ) < (R.L n : ℝ) ^ 3 := by have := NeZero.pos (R.L n); positivity
    have hg0 := GapALegalForm.grad_nonneg (v' n)
    have h3 : avg (R.L n) (fun x => if x ∈ (R.st n s z.1 z.2).D then ‖w n x - v' n x‖ ^ 2 else 0) ≤ C * (Z * R.T n) := by
      rw [avg, inv_mul_le_iff₀ hN, ← Finset.sum_filter, Finset.filter_univ_mem]
      have : 0 ≤ (2 * θ * R.τ s)⁻¹ * torusGradNormSq (R.L n) (v' n) := by positivity
      linarith
    have h4 : ∀ x, ‖(((R.pS hc s) ^ 2 : C(R.Env, ℝ)) (R.X n z.1 z.2 x) : ℂ) * (v' n x - ψ n x)‖ ^ 2 ≤
        (C / c) ^ 4 * (2 * (if x ∈ (R.st n s z.1 z.2).D then ‖w n x - v' n x‖ ^ 2 else 0) + 2 * (√(R.T n) * ‖φ‖) ^ 2) := fun x => by
      have e1 : ((R.pS hc s) ^ 2 : C(R.Env, ℝ)) (R.X n z.1 z.2 x) = (R.st n s z.1 z.2).p x ^ 2 := by
        rw [ContinuousMap.pow_apply]; exact congrArg (· ^ 2) (hM.pM_eq hc x)
      rw [e1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul]
      by_cases hx : x ∈ (R.st n s z.1 z.2).D
      · obtain ⟨q1, q2⟩ := p_mem h.rc hc hsM hz x
        rw [ite_eq_left hx]
        refine mul_le_mul (pow_le_pow_left₀ q1 q2 4) ?_ (sq_nonneg _) (by positivity)
        have e2 : v' n x - ψ n x = -(w n x - v' n x) + (w n x - ψ n x) := by ring
        rw [e2]
        refine (norm_sq_two _ _).trans (add_le_add (by rw [norm_neg]) ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hwψ n x) 2) zero_le_two
      · have : (R.st n s z.1 z.2).p x = 0 := by rw [StageRec.p, (hM.supp x hx).2, zero_div]
        rw [this]; simp; positivity
    refine (avg_mono h4).trans ?_
    rw [avg_smul, avg_add, avg_smul, avg_const]
    gcongr
  · filter_upwards [hev] with n ⟨_, hn⟩
    have hN : (0 : ℝ) < (R.L n : ℝ) ^ 3 := by have := NeZero.pos (R.L n); positivity
    have h3 : 0 ≤ ∑ x ∈ (R.st n s z.1 z.2).D, ‖w n x - v' n x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h4 : (2 * θ * R.τ s)⁻¹ * torusGradNormSq (R.L n) (v' n) ≤ C * ((R.L n : ℝ) ^ 3 * (Z * R.T n)) := by linarith
    rw [inv_mul_le_iff₀ hbθ] at h4
    rw [inv_mul_le_iff₀ hN]
    refine h4.trans (le_of_eq ?_)
    rw [hZ]; field_simp; ring

end RunData

end

end Anderson3D.Diffu
