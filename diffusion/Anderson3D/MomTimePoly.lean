import Anderson3D.MomTimePath
import Anderson3D.MomTimeFc

/-!
# Time transfer: polynomial approximation of the time-evolved filter

For `F` with a Fourier representation `SRep F g` and `fT T F x = e^{-i T x} F x`:

* `poly_approx`: on `|x| ≤ M`, `fT T F` is within `Ek g M T k` of a polynomial of degree `< k`.
* `lat_far`: the lattice entry `⟨δ_x, fT(H) δ_y⟩` is at most `Ek g (6 + |σ|) T |x - y|₁`.
* `lat_tor`: lattice and periodic torus entries differ by at most `2 Ek g (6 + |σ|) T k` when the box is large.
* `eig_le_tor`: the eigenvalues of the torus Hamiltonian lie in `[-(6 + |σ|), 6 + |σ|]`.
-/

namespace Anderson3D.MomTime

open MeasureTheory Anderson3D.Operator AndersonTools.Traces Anderson3D.Damp

noncomputable section

/-- The approximation error. -/
def Ek (g : ℝ → ℂ) (M T : ℝ) (k : ℕ) : ℝ :=
  (∫ τ, ‖g τ‖) * Real.exp (-(k : ℝ) / 2) +
    (∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖) * (2 * Real.exp 2 * M * T / k) ^ 6

/-- The filter at time `T`: `e^{-i T x} F x`. -/
def fT (T : ℝ) (F : ℝ → ℂ) : ℝ → ℂ := fun l => Complex.exp (-(Complex.I * (T : ℂ) * (l : ℂ))) * F l

lemma continuous_fT {F : ℝ → ℂ} (hFc : Continuous F) (T : ℝ) : Continuous (fT T F) := by
  unfold fT
  exact (by fun_prop : Continuous fun l : ℝ => Complex.exp (-(Complex.I * (T : ℂ) * (l : ℂ)))).mul hFc

/-! ### Taylor remainder of the exponential -/

lemma taylor_le (k : ℕ) (hk : 1 ≤ k) (z : ℂ) (hz : ‖z‖ ≤ k / Real.exp 2) :
    ‖Complex.exp z - ∑ j ∈ Finset.range k, z ^ j / (j.factorial : ℂ)‖ ≤ Real.exp (-(k : ℝ) / 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have he2 : 2 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have hz2 : ‖z‖ ≤ k / 2 := hz.trans (div_le_div_of_nonneg_left hk0.le two_pos he2)
  have hz1 : ‖z‖ / (k.succ : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hA0 : 0 ≤ (k : ℝ) ^ k / k.factorial := by positivity
  have hs : 2 * ((k : ℝ) ^ k / k.factorial) ≤ Real.exp ((k : ℝ) / 2) * Real.exp k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      have e1 := Real.add_one_le_exp (((1 : ℕ) : ℝ) / 2)
      have e2 := Real.add_one_le_exp ((1 : ℕ) : ℝ)
      have hA : ((1 : ℕ) : ℝ) ^ 1 / ((Nat.factorial 1 : ℕ) : ℝ) = 1 := by norm_num
      rw [hA]
      push_cast at e1 e2 ⊢
      nlinarith
    · have h2 : (2 : ℝ) ≤ Real.exp ((k : ℝ) / 2) := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast h
        linarith [Real.add_one_le_exp ((k : ℝ) / 2)]
      exact mul_le_mul h2 (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg k) k) hA0
        (Real.exp_pos _).le
  calc ‖Complex.exp z - ∑ j ∈ Finset.range k, z ^ j / (j.factorial : ℂ)‖
      ≤ ‖z‖ ^ k / k.factorial * 2 := Complex.exp_bound' hz1
    _ ≤ ((k : ℝ) / Real.exp 2) ^ k / k.factorial * 2 := by gcongr
    _ = 2 * ((k : ℝ) ^ k / k.factorial) / Real.exp (2 * k) := by
        rw [div_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) 2]
        ring
    _ ≤ Real.exp (-(k : ℝ) / 2) := by
        rw [div_le_iff₀ (Real.exp_pos _)]
        have e : Real.exp (-(k : ℝ) / 2) * Real.exp (2 * k) = Real.exp ((k : ℝ) / 2) * Real.exp k := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        rw [e]
        exact hs

/-! ### The truncated Taylor coefficients -/

/-- `1_{|τ - T| ≤ r} g τ (i(τ - T))^j / j!`. -/
def tcoef (g : ℝ → ℂ) (T r : ℝ) (j : ℕ) (τ : ℝ) : ℂ :=
  Set.indicator {τ : ℝ | |τ - T| ≤ r}
    (fun τ => g τ * ((Complex.I * ((τ - T : ℝ) : ℂ)) ^ j / (j.factorial : ℂ))) τ

lemma tcoef_mem {g : ℝ → ℂ} {T r τ : ℝ} (j : ℕ) (h : |τ - T| ≤ r) :
    tcoef g T r j τ = g τ * ((Complex.I * ((τ - T : ℝ) : ℂ)) ^ j / (j.factorial : ℂ)) :=
  Set.indicator_of_mem (s := {τ : ℝ | |τ - T| ≤ r}) h _

lemma tcoef_not_mem {g : ℝ → ℂ} {T r τ : ℝ} (j : ℕ) (h : ¬ |τ - T| ≤ r) : tcoef g T r j τ = 0 :=
  Set.indicator_of_notMem (s := {τ : ℝ | |τ - T| ≤ r}) h _

lemma tcoef_int {g : ℝ → ℂ} (hg : Integrable g) (T r : ℝ) (j : ℕ) : Integrable (tcoef g T r j) := by
  have hS : MeasurableSet {τ : ℝ | |τ - T| ≤ r} :=
    (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
  unfold tcoef
  refine (integrable_indicator_iff hS).2 ?_
  have hb : Integrable fun τ => ‖g τ‖ * (r ^ j / (j.factorial : ℝ)) := hg.norm.mul_const _
  refine Integrable.mono' hb.integrableOn ((hg.aestronglyMeasurable.mul (by fun_prop : Continuous fun τ : ℝ =>
    (Complex.I * ((τ - T : ℝ) : ℂ)) ^ j / (j.factorial : ℂ)).aestronglyMeasurable).restrict) ?_
  refine (ae_restrict_mem hS).mono fun τ hτ => ?_
  have hτ' : |τ - T| ≤ r := hτ
  rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast]
  gcongr

/-! ### Polynomial approximation -/

theorem poly_approx {F g : ℝ → ℂ} (hF : SRep F g) {M T : ℝ} (hT : 1 ≤ T) (hM : 0 < M) (k : ℕ)
    (hk : 1 ≤ k) : ∃ c : ℕ → ℂ, ∀ x : ℝ, |x| ≤ M →
      ‖fT T F x - ∑ j ∈ Finset.range k, c j * (x : ℂ) ^ j‖ ≤ Ek g M T k := by
  obtain ⟨hg, hg6, hFg⟩ := hF
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have he : 0 < Real.exp 2 := Real.exp_pos 2
  have hEM : 0 < Real.exp 2 * M := mul_pos he hM
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = k / (Real.exp 2 * M) := ⟨_, rfl⟩
  have hrk : r * (Real.exp 2 * M) = k := by rw [hr]; field_simp
  have hr0 : 0 < r := by rw [hr]; positivity
  have hQ : 0 ≤ 2 * Real.exp 2 * M * T / k :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he.le) hM.le) (by linarith)) hk0.le
  refine ⟨fun j => ∫ τ, tcoef g T r j τ, fun x hx => ?_⟩
  show ‖fT T F x - ∑ j ∈ Finset.range k, (∫ τ, tcoef g T r j τ) * (x : ℂ) ^ j‖ ≤ Ek g M T k
  have hfT : fT T F x = ∫ τ, g τ * Complex.exp (Complex.I * (((τ - T) * x : ℝ) : ℂ)) := by
    simp only [fT]
    rw [hFg x, ← integral_const_mul]
    congr 1
    ext τ
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hp : ∑ j ∈ Finset.range k, (∫ τ, tcoef g T r j τ) * (x : ℂ) ^ j =
      ∫ τ, ∑ j ∈ Finset.range k, tcoef g T r j τ * (x : ℂ) ^ j := by
    rw [integral_finsetSum _ fun j _ => (tcoef_int hg T r j).mul_const ((x : ℂ) ^ j)]
    exact Finset.sum_congr rfl fun j _ => (integral_mul_const _ _).symm
  have hi1 : Integrable fun τ => g τ * Complex.exp (Complex.I * (((τ - T) * x : ℝ) : ℂ)) := by
    refine hg.norm.mono' (hg.aestronglyMeasurable.mul (by fun_prop : Continuous fun τ : ℝ =>
      Complex.exp (Complex.I * (((τ - T) * x : ℝ) : ℂ))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun τ => ?_)
    rw [norm_mul, norm_exp_I_mul, mul_one]
  have hi2 : Integrable fun τ => ∑ j ∈ Finset.range k, tcoef g T r j τ * (x : ℂ) ^ j :=
    integrable_finsetSum _ fun j _ => (tcoef_int hg T r j).mul_const ((x : ℂ) ^ j)
  have hE : Integrable fun τ => ‖g τ‖ * Real.exp (-(k : ℝ) / 2) +
      (1 + |τ|) ^ 6 * ‖g τ‖ * (2 * Real.exp 2 * M * T / k) ^ 6 :=
    (hg.norm.mul_const _).add (hg6.mul_const _)
  have hEk : ∫ τ, (‖g τ‖ * Real.exp (-(k : ℝ) / 2) +
      (1 + |τ|) ^ 6 * ‖g τ‖ * (2 * Real.exp 2 * M * T / k) ^ 6) = Ek g M T k := by
    rw [integral_add (hg.norm.mul_const _) (hg6.mul_const _), integral_mul_const, integral_mul_const]
    rfl
  rw [hfT, hp, ← integral_sub hi1 hi2, ← hEk]
  refine norm_integral_le_of_norm_le hE (Filter.Eventually.of_forall fun τ => ?_)
  by_cases hτ : |τ - T| ≤ r
  · have hsum : ∑ j ∈ Finset.range k, tcoef g T r j τ * (x : ℂ) ^ j =
        g τ * ∑ j ∈ Finset.range k, (Complex.I * (((τ - T) * x : ℝ) : ℂ)) ^ j / (j.factorial : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tcoef_mem j hτ]
      simp only [Complex.ofReal_mul, mul_pow]
      ring
    have hz : ‖Complex.I * (((τ - T) * x : ℝ) : ℂ)‖ ≤ k / Real.exp 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc |τ - T| * |x| ≤ r * M := mul_le_mul hτ hx (abs_nonneg _) hr0.le
        _ = k / Real.exp 2 := by rw [hr]; field_simp
    rw [hsum, ← mul_sub, norm_mul]
    have h1 := mul_le_mul_of_nonneg_left (taylor_le k hk _ hz) (norm_nonneg (g τ))
    have h2 : 0 ≤ (1 + |τ|) ^ 6 * ‖g τ‖ * (2 * Real.exp 2 * M * T / k) ^ 6 :=
      mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (pow_nonneg hQ 6)
    linarith
  · have hsum : ∑ j ∈ Finset.range k, tcoef g T r j τ * (x : ℂ) ^ j = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [tcoef_not_mem j hτ, zero_mul]
    rw [hsum, sub_zero, norm_mul, norm_exp_I_mul, mul_one]
    have hlt : r < |τ - T| := lt_of_not_ge hτ
    have h1 : |τ - T| ≤ |τ| + T :=
      abs_le.mpr ⟨by linarith [neg_abs_le τ], by linarith [le_abs_self τ]⟩
    have h2 : |τ| + T ≤ (1 + |τ|) * (2 * T) := by nlinarith [abs_nonneg τ]
    have h3 : 1 ≤ (1 + |τ|) * (2 * Real.exp 2 * M * T / k) := by
      rw [mul_div_assoc', le_div_iff₀ hk0, one_mul]
      calc (k : ℝ) = r * (Real.exp 2 * M) := hrk.symm
        _ ≤ |τ - T| * (Real.exp 2 * M) := mul_le_mul_of_nonneg_right hlt.le hEM.le
        _ ≤ (1 + |τ|) * (2 * T) * (Real.exp 2 * M) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) hEM.le
        _ = (1 + |τ|) * (2 * Real.exp 2 * M * T) := by ring
    have h4 : 1 ≤ ((1 + |τ|) * (2 * Real.exp 2 * M * T / k)) ^ 6 := one_le_pow₀ h3
    have h5 : ‖g τ‖ ≤ (1 + |τ|) ^ 6 * ‖g τ‖ * (2 * Real.exp 2 * M * T / k) ^ 6 := by
      calc ‖g τ‖ = ‖g τ‖ * 1 := (mul_one _).symm
        _ ≤ ‖g τ‖ * ((1 + |τ|) * (2 * Real.exp 2 * M * T / k)) ^ 6 :=
            mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
        _ = (1 + |τ|) ^ 6 * ‖g τ‖ * (2 * Real.exp 2 * M * T / k) ^ 6 := by ring
    have h6 : 0 ≤ ‖g τ‖ * Real.exp (-(k : ℝ) / 2) := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    linarith

/-! ### Polynomials of operators -/

lemma cfcC_pow {A : Op3D} (hA : IsSelfAdjoint A) (j : ℕ) :
    cfcC (fun t : ℝ => (t : ℂ) ^ j) A = A ^ j := by
  induction j with
  | zero =>
    simp only [pow_zero]
    rw [cfcC_const (1 : ℂ) hA, one_smul]
  | succ j ih =>
    rw [show (fun t : ℝ => (t : ℂ) ^ (j + 1)) = fun t : ℝ => (t : ℂ) ^ j * (t : ℂ) from
        funext fun t => pow_succ _ _,
      cfcC_mul (by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ j).continuousOn
        (by fun_prop : Continuous fun t : ℝ => (t : ℂ)).continuousOn, ih, cfcC_id hA, pow_succ]

lemma cfcC_poly {A : Op3D} (hA : IsSelfAdjoint A) (c : ℕ → ℂ) (n : ℕ) :
    cfcC (fun t : ℝ => ∑ j ∈ Finset.range n, c j * (t : ℂ) ^ j) A =
      ∑ j ∈ Finset.range n, c j • A ^ j := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_zero]
    rw [cfcC_const (0 : ℂ) hA]
    exact zero_smul ℂ (1 : Op3D)
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    rw [cfcC_add (continuous_finsetSum _ fun j _ => by fun_prop :
          Continuous fun t : ℝ => ∑ j ∈ Finset.range n, c j * (t : ℂ) ^ j).continuousOn
        (by fun_prop : Continuous fun t : ℝ => c n * (t : ℂ) ^ n).continuousOn, ih,
      cfcC_mul (by fun_prop : Continuous fun _ : ℝ => c n).continuousOn
        (by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ n).continuousOn,
      cfcC_const _ hA, cfcC_pow hA, smul_mul_assoc, one_mul]

lemma poly_entry (σ : ℝ) (ω : Config3D) (c : ℕ → ℂ) (n : ℕ) (x y : Site3D) :
    ((∑ j ∈ Finset.range n, c j • (ham3D σ ω) ^ j) (siteBasis y)) x =
      ∑ j ∈ Finset.range n, c j * (((ham3D σ ω) ^ j) (siteBasis y)) x := by
  change evalAt x _ = _
  rw [sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply, map_smul, evalAt_apply, smul_eq_mul]

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma fn_pow {H : Matrix n n ℂ} (hH : H.IsHermitian) (j : ℕ) : fn hH (fun x => (x : ℂ) ^ j) = H ^ j := by
  induction j with
  | zero =>
    simp only [pow_zero]
    exact fn_one hH
  | succ j ih =>
    rw [show (fun x : ℝ => (x : ℂ) ^ (j + 1)) = fun x : ℝ => (x : ℂ) ^ j * (x : ℂ) from
        funext fun x => pow_succ _ _, ← fn_mul, ih, fn_id, pow_succ]

lemma fn_poly {H : Matrix n n ℂ} (hH : H.IsHermitian) (c : ℕ → ℂ) (m : ℕ) :
    fn hH (fun x => ∑ j ∈ Finset.range m, c j * (x : ℂ) ^ j) = ∑ j ∈ Finset.range m, c j • H ^ j := by
  induction m with
  | zero =>
    simp only [Finset.sum_range_zero]
    have h := fn_smul hH 0 fun _ => 1
    simp only [zero_mul, zero_smul] at h
    exact h
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    rw [← fn_add, ih, fn_smul, fn_pow]

/-! ### The torus Hamiltonian is bounded by `6 + |σ|` -/

lemma opNormLe_torusAdj (L : ℕ) [NeZero L] : OpNormLe (torusAdj3D L) 6 := by
  refine ⟨by norm_num, fun φ => ?_⟩
  have e : (torusAdj3D L).mulVec φ = ∑ k : Fin 6, fun u => φ (u - torusStep L k) := by
    funext u
    rw [torusAdj3D_mulVec, Finset.sum_apply]
  have hs : ∀ k : Fin 6, vecNorm (fun u => φ (u - torusStep L k)) = vecNorm φ := fun k => by
    unfold vecNorm vecNormSq
    congr 1
    exact Equiv.sum_comp (Equiv.subRight (torusStep L k)) (fun u => ‖φ u‖ ^ 2)
  rw [e]
  calc vecNorm (∑ k : Fin 6, fun u => φ (u - torusStep L k))
      ≤ ∑ k : Fin 6, vecNorm (fun u => φ (u - torusStep L k)) :=
        Finset.le_sum_of_subadditive vecNorm vecNorm_zero.le vecNorm_add_le _ _
    _ = 6 * vecNorm φ := by
        simp only [hs]
        simp

lemma opNormLe_torusPot (L : ℕ) [NeZero L] (ω : Config3D) : OpNormLe (torusPot3D L ω) 1 := by
  unfold torusPot3D
  refine opNormLe_diagonal _ zero_le_one fun u => ?_
  unfold signVal
  split_ifs <;> simp

lemma opNormLe_torusHam (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) :
    OpNormLe (torusHam3D L σ ω) (6 + |σ|) := by
  have h := opNormLe_add (opNormLe_neg (opNormLe_torusAdj L)) (opNormLe_smul (σ : ℂ) (opNormLe_torusPot L ω))
  rw [Complex.norm_real, Real.norm_eq_abs, mul_one] at h
  unfold torusHam3D
  exact h

lemma eig_le_tor (L : ℕ) [NeZero L] (σ : ℝ) (ω : Config3D) (i : Torus3D L) :
    |(torusHam3D_isHermitian L σ ω).eigenvalues i| ≤ 6 + |σ| := by
  have h := (opNormLe_torusHam L σ ω).2 (⇑((torusHam3D_isHermitian L σ ω).eigenvectorBasis i))
  rw [mulVec_eigenvectorBasis_csmul, vecNorm_smul, vecNorm_eigenvectorBasis, mul_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-! ### Lattice entries far from the diagonal and comparison with the torus -/

lemma lat_split {F : ℝ → ℂ} (hFc : Continuous F) {T : ℝ} (σ : ℝ) (ω : Config3D) (c : ℕ → ℂ) (k : ℕ)
    (x y : Site3D) :
    ((cfcC (fT T F) (ham3D σ ω)) (siteBasis y)) x =
      ((cfcC (fun t => fT T F t - ∑ j ∈ Finset.range k, c j * (t : ℂ) ^ j) (ham3D σ ω)) (siteBasis y)) x +
        ∑ j ∈ Finset.range k, c j * (((ham3D σ ω) ^ j) (siteBasis y)) x := by
  have hpc : Continuous fun t : ℝ => ∑ j ∈ Finset.range k, c j * (t : ℂ) ^ j :=
    continuous_finsetSum _ fun j _ => by fun_prop
  rw [cfcC_sub (continuous_fT hFc T).continuousOn hpc.continuousOn, cfcC_poly (isSelfAdjoint_ham3D σ ω),
    ← poly_entry, sub_apply, lp.coeFn_sub, Pi.sub_apply, sub_add_cancel]

lemma lat_err_le {F g : ℝ → ℂ} (hFc : Continuous F) {T : ℝ} (σ : ℝ) (ω : Config3D)
    (c : ℕ → ℂ) (k : ℕ) (x y : Site3D)
    (hc : ∀ x : ℝ, |x| ≤ 6 + |σ| → ‖fT T F x - ∑ j ∈ Finset.range k, c j * (x : ℂ) ^ j‖ ≤ Ek g (6 + |σ|) T k) :
    ‖((cfcC (fun t => fT T F t - ∑ j ∈ Finset.range k, c j * (t : ℂ) ^ j) (ham3D σ ω)) (siteBasis y)) x‖ ≤
      Ek g (6 + |σ|) T k := by
  have hpc : Continuous fun t : ℝ => ∑ j ∈ Finset.range k, c j * (t : ℂ) ^ j :=
    continuous_finsetSum _ fun j _ => by fun_prop
  have hE0 : 0 ≤ Ek g (6 + |σ|) T k := (norm_nonneg _).trans (hc 0 (by rw [abs_zero]; positivity))
  calc _ ≤ ‖(cfcC (fun t => fT T F t - ∑ j ∈ Finset.range k, c j * (t : ℂ) ^ j) (ham3D σ ω)) (siteBasis y)‖ :=
        lp.norm_apply_le_norm two_ne_zero _ x
    _ ≤ ‖cfcC (fun t => fT T F t - ∑ j ∈ Finset.range k, c j * (t : ℂ) ^ j) (ham3D σ ω)‖ * ‖siteBasis y‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ Ek g (6 + |σ|) T k * 1 := by
        rw [norm_siteBasis]
        refine mul_le_mul_of_nonneg_right (norm_cfcC_le ((continuous_fT hFc T).sub hpc).continuousOn hE0
          fun t ht => hc t (abs_le.mpr (spectrum_ham3D_subset σ ω ht))) zero_le_one
    _ = Ek g (6 + |σ|) T k := mul_one _

theorem lat_far {F g : ℝ → ℂ} (hF : SRep F g) (hFc : Continuous F) {T : ℝ} (σ : ℝ) (ω : Config3D)
    (hT : 1 ≤ T) (x y : Site3D) (hk : 1 ≤ l1Dist3D x y) :
    ‖(cfcC (fT T F) (ham3D σ ω) (siteBasis y)) x‖ ≤ Ek g (6 + |σ|) T (l1Dist3D x y) := by
  obtain ⟨c, hc⟩ := poly_approx hF hT (by positivity : (0 : ℝ) < 6 + |σ|) (l1Dist3D x y) hk
  have hz : ∑ j ∈ Finset.range (l1Dist3D x y), c j * (((ham3D σ ω) ^ j) (siteBasis y)) x = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [lat_pow_far σ ω x y j (Finset.mem_range.mp hj), mul_zero]
  rw [lat_split hFc σ ω c (l1Dist3D x y) x y, hz, add_zero]
  exact lat_err_le hFc σ ω c _ x y hc

theorem lat_tor {F g : ℝ → ℂ} (hF : SRep F g) (hFc : Continuous F) {T : ℝ} (σ : ℝ) (ω : Config3D)
    (hT : 1 ≤ T) (L : ℕ) [NeZero L] (k : ℕ) (hk : 1 ≤ k) (x y : Site3D)
    (hy : 2 * (linfDist3D y 0 + k) < L) (hx : 2 * linfDist3D x 0 < L) :
    ‖(cfcC (fT T F) (ham3D σ ω) (siteBasis y)) x -
        Damp.fn (torusHam3D_isHermitian L σ ω) (fT T F) (projTorus L x) (projTorus L y)‖ ≤
      2 * Ek g (6 + |σ|) T k := by
  obtain ⟨c, hc⟩ := poly_approx hF hT (by positivity : (0 : ℝ) < 6 + |σ|) k hk
  have hE0 : 0 ≤ Ek g (6 + |σ|) T k := (norm_nonneg _).trans (hc 0 (by rw [abs_zero]; positivity))
  set hHt := torusHam3D_isHermitian L σ ω
  have htor : fn hHt (fT T F) = fn hHt (fun t => fT T F t - ∑ j ∈ Finset.range k, c j * (t : ℂ) ^ j) +
      ∑ j ∈ Finset.range k, c j • (torusHam3D L σ ω) ^ j := by
    rw [← fn_poly hHt, fn_add]
    congr 1
    funext t
    exact (sub_add_cancel _ _).symm
  have hent : (∑ j ∈ Finset.range k, c j • (torusHam3D L σ ω) ^ j) (projTorus L x) (projTorus L y) =
      ∑ j ∈ Finset.range k, c j * (((ham3D σ ω) ^ j) (siteBasis y)) x := by
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [Matrix.smul_apply, smul_eq_mul, tor_pow_eq L σ ω x y j (by omega) hx]
  rw [lat_split hFc σ ω c k x y, htor, Matrix.add_apply, hent, add_sub_add_right_eq_sub]
  have h1 := lat_err_le hFc σ ω c k x y hc
  have h2 : ‖fn hHt (fun t => fT T F t - ∑ j ∈ Finset.range k, c j * (t : ℂ) ^ j)
      (projTorus L x) (projTorus L y)‖ ≤ Ek g (6 + |σ|) T k :=
    entry_le (opNormLe_fn hHt (f := fun t => fT T F t - ∑ j ∈ Finset.range k, c j * (t : ℂ) ^ j) hE0 fun i => hc _ (eig_le_tor L σ ω i)) _ _
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ Ek g (6 + |σ|) T k + Ek g (6 + |σ|) T k := add_le_add h1 h2
    _ = 2 * Ek g (6 + |σ|) T k := by ring

end

end Anderson3D.MomTime
