import Anderson3D.VarStepConsts
import Anderson3D.VarStepBaire
import Anderson3D.BdryStepSeq

/-!
# One depth and one bound for the constants at many steps

The finished proof gives, for each step `q`, constants chosen before the disorder. Here all of them are bounded by one
number `N`, and the depth of the stored resets is one number `D`, for a set of steps which is non-meagre in every open
part of an interval.

* `numbers c R` : the constants of the one-stage theorems, and inverses of the thresholds.
* `Unif c R N` : the rows of the run at every horizon, the fixed values `RunConst` of the constants that the rules read, with `numbers ≤ N`, and the smallness conditions and mask bounds with
  `N` and `1/N`.
* `Good X q D N` : constants with step `q`, depth `D`, `Unif`, and a further condition `X`.
* `Source X` : at every large step and every large depth there are constants with all rows for which `X` holds for all large
  `N`. `source_of_forall` : this is so if `X` holds for all large `N` at every constant tuple with all rows. Tuples with more
  properties come from `exists_violRows_ge` (`VarStepAug.lean`).
* **`exists_fat_good`** : `D` is fixed first, `N` after it (two Baire steps). The interval can be taken in `(1 - w, 1)` for any
  `w > 0`; conditions on the size of `1 - q` which do not depend on `q` are imposed there.

`X` is for the constants of other files. It may contain lower bounds for the depth `c.D`.
-/

namespace Anderson3D.VarStep

open scoped BigOperators
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.Buf0 Anderson3D.GapC
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapAReset2 Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapCGlue
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- Weaker constants in `MaskBounds`. -/
lemma maskBounds_mono {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
    {I₀ : RepairedStageReplayInputs P H} {G : RunGeometryContract P H S0 I₀} {co cc C_V C_Y c_Y ζ θ N e : ℝ}
    (h : MaskBounds I₀ G co cc C_V C_Y c_Y ζ θ) (h1 : C_V ≤ N) (h2 : C_Y ≤ N) (h2' : 0 ≤ C_Y) (h3 : e ≤ c_Y) (h4 : e ≤ ζ)
    (h5 : e ≤ θ) (he : 0 < e) : MaskBounds I₀ G co cc N N e e e where
  margV := fun n hn i => (h.margV n hn i).trans (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg n))
  probY := fun n hn hz i => by
    refine (h.probY n hn hz i).trans ?_
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have k1 : Real.exp (-c_Y * (n : ℝ) ^ ζ) ≤ Real.exp (-e * (n : ℝ) ^ e) := by
      refine Real.exp_le_exp.2 ?_
      have k2 := Real.rpow_le_rpow_of_exponent_le hn1 h4
      have k3 := mul_le_mul h3 k2 (Real.rpow_nonneg (Nat.cast_nonneg n) _) (he.le.trans h3)
      linarith
    have k4 := Real.rpow_le_rpow_of_exponent_ge (H.clock_pos H.m) (H.clock_le_one H.m) h5
    have k5 := Real.rpow_nonneg (H.clock_pos H.m).le e
    exact mul_le_mul h2 (add_le_add k1 k4)
      (add_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (H.clock_pos H.m).le _)) (h2'.trans h2)
  bad := h.bad
  mark := h.mark

/-- The constants of the one-stage theorems, and the inverses of the thresholds. -/
def numbers (c : Consts4 ha hab hb) (R : Rows c.k) : List ℝ :=
  [c.k.C_e, c.k.C₀, c.k.Kr, c.k.C_D, c.k.Kc, c.k.Cj, c.k.Cθ, c.C_L, c.C_pre, c.k.KS.C_ord_cut, c.k.KS.C_heat_cut,
    greenK c.k, stepK c.k, endC c.k, cellC c.k, (1 - sumRho c.k)⁻¹, c.k.σ_exec⁻¹, R.fam.c_ord_cut, R.fam.c_ord_cut⁻¹,
    R.fam.c_clr_cut, R.fam.c_clr_cut⁻¹]

/-- **One constant tuple with the bound `N`.** -/
structure Unif (c : Consts4 ha hab hb) (R : Rows c.k) (N : ℕ) : Prop where
  N_pos : 0 < N
  T_eq : ∀ z, R.T z = stdT c.k c.D z
  fixed : RunConst c
  rowsAt : ∀ z : Hz c.k, RowsAt c z
  nums : ∀ x ∈ numbers c R, x ≤ N
  prec : ∀ z : Hz c.k, z.H.clock 0 ≤ (N : ℝ)⁻¹ → PrecSmall z.P z.H
  mask : ∀ z : Hz c.k, z.H.clock 0 ≤ (N : ℝ)⁻¹ → (z.H.L : ℝ) ≤ 4 * (z.H.clock z.H.m) ^ (-20 : ℝ) →
    MaskBounds (R.inp z) (R.geo z) R.fam.c_ord_cut R.fam.c_clr_cut N N (N : ℝ)⁻¹ (N : ℝ)⁻¹ (N : ℝ)⁻¹

/-- Every constant tuple with all rows has such bounds, from one `N` on. -/
theorem exists_unif {c : Consts4 ha hab hb} (R : Rows c.k) (hR : ∀ z, R.T z = stdT c.k c.D z)
    (hf : RunConst c) (hrows : ∀ z : Hz c.k, RowsAt c z) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Unif c R N := by
  obtain ⟨p, hp, hprec⟩ := exists_prec c.k
  obtain ⟨t₀, C_V, C_Y, c_Y, ζ, θ, g1, -, g3, g4, g5, g6, hM⟩ := exists_maskBounds ha hab hb R.fam
  have small : ∀ {x : ℝ}, 0 < x → ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ ≤ x := fun hx =>
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hx
  have large : ∀ x : ℝ, ∀ᶠ N : ℕ in atTop, x ≤ N := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have hnum : ∀ l : List ℝ, ∀ᶠ N : ℕ in atTop, ∀ x ∈ l, x ≤ N := fun l => by
    induction l with
    | nil => exact Eventually.of_forall fun _ => by simp
    | cons y l ih =>
      filter_upwards [large y, ih] with N h1 h2 x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h1
      · exact h2 x hx
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop 1, hnum (numbers c R), small hp, small g1, large C_V, large C_Y, small g4,
    small g5, small g6] with N n1 n2 n3 n4 n5 n6 n7 n8 n9
  exact ⟨n1, hR, hf, hrows, n2, fun z hz => hprec z (hz.trans n3), fun z hz hL =>
    maskBounds_mono (hM z.σ z.hσ0 z.hσ_lt z.H z.ht0 (hz.trans n4) hL) n5 n6 g3 n7 n8 n9
      (inv_pos.2 (by exact_mod_cast n1))⟩

/-- **Legality at every stage of the exact run**, off the cuts. -/
theorem finSt_legal {c : Consts4 ha hab hb} (R : Rows c.k) (z : Hz c.k) (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω n hn).cuts : Set ℝ)) :
    (finSt R z ω n hn E).stage = n ∧ LegalStageBoundary z.P z.H (fullOmegaTrueSign ω) (finSt R z ω n hn E) :=
  (repairedRun z.P z.H z.S0 (R.inp z) ω n hn).legal E hE hc

namespace Unif

variable {c : Consts4 ha hab hb} {R : Rows c.k} {N : ℕ} (U : Unif c R N)
include U

lemma N_pos' : (0 : ℝ) < N := by exact_mod_cast U.N_pos

lemma green (z : Hz c.k) : SweepGreenRow z (R.T z) := by rw [U.T_eq]; exact (U.rowsAt z).green

lemma greenK_le : greenK c.k ≤ N := U.nums _ (by simp [numbers])
lemma endC_le : endC c.k ≤ N := U.nums _ (by simp [numbers])
lemma cellC_le : cellC c.k ≤ N := U.nums _ (by simp [numbers])

lemma le_σ_exec : (N : ℝ)⁻¹ ≤ c.k.σ_exec :=
  inv_le_of_inv_le₀ c.k.hσ_pos (U.nums _ (by simp [numbers]))

lemma le_co : (N : ℝ)⁻¹ ≤ R.fam.c_ord_cut :=
  inv_le_of_inv_le₀ R.fam.hcord_pos (U.nums _ (by simp [numbers]))

lemma le_cc : (N : ℝ)⁻¹ ≤ R.fam.c_clr_cut :=
  inv_le_of_inv_le₀ R.fam.hcclr_pos (U.nums _ (by simp [numbers]))

lemma sumRho_le : sumRho c.k ≤ 1 - (N : ℝ)⁻¹ := by
  have h1 := inv_le_of_inv_le₀ (sub_pos.2 (sumRho_lt_one c.k)) (U.nums _ (by simp [numbers]))
  linarith

/-- **One stage moves the full inverse by at most `N t_n ^ (exp3 / 2)`** at surviving sites without a planned flip. -/
theorem stage_green (z : Hz c.k) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS) (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((runOf (U.rowsAt z) G ω (n + 1) hn).cuts : Set ℝ)) {i j : Torus3D z.H.L}
    (hi : i ∈ ((runOf (U.rowsAt z) G ω (n + 1) hn).state E).activeSet)
    (hj : j ∈ ((runOf (U.rowsAt z) G ω (n + 1) hn).state E).activeSet)
    (hsi : planSign ω n i = planSign ω (n + 1) i) (hsj : planSign ω n j = planSign ω (n + 1) j) :
    ‖((runOf (U.rowsAt z) G ω (n + 1) hn).state E).fullRes i j -
      ((runOf (U.rowsAt z) G ω n (Nat.le_of_succ_le hn)).state E).fullRes i j‖ ≤ N * z.H.clock n ^ (exp3 / 2) :=
  (runOf_green (U.rowsAt z) G ω n hn hE hc hi hj hsi hsj).trans
    (mul_le_mul_of_nonneg_right U.greenK_le (Real.rpow_nonneg (z.H.clock_pos n).le _))

end Unif

/-! ## The set of good steps -/

/-- Further condition on the constants. It has to hold for all large `N`. -/
abbrev Extra (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) := ∀ c : Consts4 ha hab hb, Rows c.k → ℕ → Prop

/-- The step `q` is good for the depth `D` and the bound `N`. -/
def Good (X : Extra ha hab hb) (q : ℝ) (D N : ℕ) : Prop :=
  ∃ (c : Consts4 ha hab hb) (R : Rows c.k), c.k.q = q ∧ c.D = D ∧ Unif c R N ∧ X c R N

/-- At every large step, and every depth above a threshold which depends on the step, there are constants with all rows for
which `X` holds for all large `N`. -/
def Source (X : Extra ha hab hb) : Prop :=
  ∃ q₀ : ℝ, 3 / 4 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ ≤ q → q < 1 → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
    ∃ (c : Consts4 ha hab hb) (R : Rows c.k), c.k.q = q ∧ c.D = D ∧ (∀ z, R.T z = stdT c.k c.D z) ∧
      RunConst c ∧ (∀ z : Hz c.k, RowsAt c z) ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → X c R N

/-- If `X` holds for all large `N` at every constant tuple with all rows, it has a source. `D₁ q` is a further lower bound for
the depth. -/
theorem source_of_forall (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (X : Extra ha hab hb) (D₁ : ℝ → ℝ)
    (hX : ∀ c R, (∀ z, R.T z = stdT c.k c.D z) → AllRows c → D₁ c.k.q ≤ c.D → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → X c R N) :
    Source X := by
  obtain ⟨q₀, h1, h2, h⟩ := exists_all_rows ha hab hb
  refine ⟨q₀, h1, h2, fun q hq hq1 => ?_⟩
  obtain ⟨D₀, -, hD⟩ := h q hq hq1
  refine ⟨max D₀ (D₁ q), fun D hDD => ?_⟩
  obtain ⟨c, c1, c2, c3, -⟩ := hD D ((le_max_left _ _).trans hDD) 1 (fun _ _ _ _ => 1) (fun _ _ _ _ _ => True)
    one_pos (fun _ _ _ _ => one_pos) fun _ _ _ _ => Eventually.of_forall fun _ => trivial
  obtain ⟨R, hR⟩ := c3.rows
  exact ⟨c, R, c1, c2, hR, c3.fixed, c3.rowsAt, hX c R hR c3 (by rw [c1, c2]; exact (le_max_right _ _).trans hDD)⟩

/-- **One depth and one bound on a large set of steps.** -/
theorem exists_fat_good {X : Extra ha hab hb} (hX : Source X) {w : ℝ} (hw : 0 < w) :
    ∃ (D N : ℕ) (α β : ℝ), α < β ∧ 3 / 4 < α ∧ 1 - w < α ∧ β < 1 ∧ Fat {q | Good X q D N} (Ioo α β) := by
  obtain ⟨q₀, h1, h2, h⟩ := hX
  have hne : (Ioo (max q₀ (1 - w)) 1).Nonempty := nonempty_Ioo.2 (max_lt h2 (by linarith))
  -- the order of the choices at one step: the depth above a threshold, then the bound
  have hgood : ∀ q ∈ Ioo (max q₀ (1 - w)) 1, ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∃ N : ℕ, Good X q D N := fun q hq => by
    obtain ⟨D₀, hD⟩ := h q ((le_max_left _ _).trans hq.1.le) hq.2
    refine ⟨Nat.ceil D₀, fun D hDD => ?_⟩
    obtain ⟨c, R, c1, c2, hR, hf, hr, N₁, hN₁⟩ := hD D ((Nat.le_ceil _).trans (by exact_mod_cast hDD))
    obtain ⟨N₀, hN₀⟩ := exists_unif R hR hf hr
    exact ⟨max N₀ N₁, c, R, c1, c2, hN₀ _ (le_max_left _ _), hN₁ _ (le_max_right _ _)⟩
  obtain ⟨D, α, β, k1, k2, k3⟩ := exists_fat isOpen_Ioo hne
    (P := fun q D₀ => ∀ D : ℕ, D₀ ≤ D → ∃ N : ℕ, Good X q D N) hgood
  obtain ⟨N, α', β', l1, l2, l3⟩ := k3.refine isOpen_Ioo (nonempty_Ioo.2 k1) (A := fun N => {q | Good X q D N})
    fun q hq => mem_iUnion.2 (hq.2 D le_rfl)
  have m1 := k2 (Ioo_subset_Icc_self (l2 (left_mem_Icc.2 l1.le)))
  have m2 := k2 (Ioo_subset_Icc_self (l2 (right_mem_Icc.2 l1.le)))
  exact ⟨D, N, α', β', l1, h1.trans ((le_max_left _ _).trans_lt m1.1), (le_max_right _ _).trans_lt m1.1, m2.2,
    l3.mono_left fun q hq => hq.2⟩

end

end Anderson3D.VarStep
