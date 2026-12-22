import Anderson3D.BdryCells
import Anderson3D.BdryStepSeq
import Anderson3D.DensDecomp
import Anderson3D.DensInstFam

/-!
# Step approximants of the endpoint inverse along one run

`Horizon.uEnt` is the entry of the endpoint inverse of the interface, zero unless both sites are active. Its damping is
read off the stored records, so it differs from the exact endpoint inverse of `Bdry.finEnt` by a power of the clock.

* `inv_perturb` : change of the damping on a set `A`, for the entries in `A × A`.
* `Rows.uEnt_close` : at almost every energy the entries are bounded, and within `C t` of `finEnt` off the discard event.
* **`exists_runSeq_step`** : one run with a uniform bound of the entries and, off the masks of a path length `l`, with
  step approximants of at most `exp (K (1 + j)^3)` cuts and error `C ρ^j`, for all stages `j` from `j₀ l` on.
-/

namespace Anderson3D.Dens

open scoped BigOperators
open Set MeasureTheory Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapC
open Anderson3D.Stage0Discharge Anderson3D.GapCRow
open Anderson3D.Multiscale.MasterRepair (coreOfRun)
open Anderson3D.FullAssemblyRepaired3
open Anderson3D.TraceBridge
open AndersonTools

noncomputable section

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Change of the damping**, entries in `A × A`. No bound of the new inverse is assumed. -/
theorem inv_perturb {M : Matrix ι ι ℂ} {d d' : ι → ℂ} {F U : Matrix ι ι ℂ} {A : Finset ι} {B ε : ℝ}
    (hF : (M - Matrix.diagonal d) * F = 1) (hU : U * (M - Matrix.diagonal d') = 1) (hd : ∀ i ∉ A, d i = 0)
    (hd' : ∀ i ∉ A, d' i = 0) (hdd : ∀ i ∈ A, ‖d' i - d i‖ ≤ ε) (hB : ∀ i ∈ A, ∀ j ∈ A, ‖F i j‖ ≤ B)
    (hs : (A.card : ℝ) * ε * B ≤ 1 / 2) {x y : ι} (hx : x ∈ A) (hy : y ∈ A) :
    ‖U x y - F x y‖ ≤ 2 * B ^ 2 * (A.card * ε) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x hx x hx)
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hdd x hx)
  have e1 : U - F = U * Matrix.diagonal (fun i => d' i - d i) * F := by
    have h3 : Matrix.diagonal (fun i => d' i - d i) = (M - Matrix.diagonal d) - (M - Matrix.diagonal d') := by
      rw [← Matrix.diagonal_sub]; abel
    rw [h3, Matrix.mul_sub, Matrix.sub_mul, hU, Matrix.one_mul, Matrix.mul_assoc, hF, Matrix.mul_one]
  obtain ⟨p, hp, hmax⟩ := (A ×ˢ A).exists_max_image (fun p => ‖U p.1 p.2‖) ⟨(x, y), Finset.mk_mem_product hx hy⟩
  set m := ‖U p.1 p.2‖
  have hm : ∀ i ∈ A, ∀ j ∈ A, ‖U i j‖ ≤ m := fun i hi j hj => hmax (i, j) (Finset.mk_mem_product hi hj)
  have key : ∀ i ∈ A, ∀ j ∈ A, ‖U i j - F i j‖ ≤ A.card * ε * B * m := fun i hi j hj => by
    rw [← Matrix.sub_apply, e1, Matrix.mul_apply,
      ← Finset.sum_subset (Finset.subset_univ A) fun k _ hk => by rw [Matrix.mul_diagonal, hd k hk, hd' k hk]; simp]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ε * B * m) fun k hk => ?_).trans (le_of_eq ?_))
    · rw [Matrix.mul_diagonal, norm_mul, norm_mul]
      calc ‖U i k‖ * ‖d' k - d k‖ * ‖F k j‖ ≤ m * ε * B :=
            mul_le_mul (mul_le_mul (hm i hi k hk) (hdd k hk) (norm_nonneg _) (norm_nonneg _)) (hB k hk j hj)
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) hε)
        _ = ε * B * m := by ring
    · rw [Finset.sum_const, nsmul_eq_mul]; ring
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
  have h1 : m ≤ 2 * B := by
    have h2 := key _ hp1 _ hp2
    have h3 := norm_sub_norm_le (U p.1 p.2) (F p.1 p.2)
    have h4 := hB _ hp1 _ hp2
    have h5 := mul_le_mul_of_nonneg_right hs (show 0 ≤ m from norm_nonneg _)
    change m - _ ≤ _ at h3
    linarith
  refine (key x hx y hy).trans ?_
  have h6 : 0 ≤ (A.card : ℝ) * ε * B := by positivity
  calc (A.card : ℝ) * ε * B * m ≤ A.card * ε * B * (2 * B) := mul_le_mul_of_nonneg_left h1 h6
    _ = _ := by ring

end Matrix

open Classical in
/-- Entry of the endpoint inverse, zero unless both sites are active. -/
def Horizon.uEnt {L : ℕ} [NeZero L] (Rh : Horizon L) (σ t : ℝ) (η : Torus3D L → Bool) (a : Rh.Aux) (E : ℝ)
    (p q : Torus3D L) : ℂ :=
  if p ∈ Rh.A η a E ∧ q ∈ Rh.A η a E then (Rh.endOp σ t η a E)⁻¹ p q else 0

/-- Bound of all entries at active sites of a legal boundary. -/
def entC (P : ScaleParams) : ℝ := diagC P + P.C_sp / P.c_A

lemma entC_nn (P : ScaleParams) : 0 ≤ entC P :=
  add_nonneg (diagC_pos P).le (div_nonneg (zero_le_one.trans P.hCsp_ge1) P.hcA_pos.le)

lemma legal_ent_le {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (hleg : LegalStageBoundary P H η st) {i j : Torus3D H.L} (hi : i ∈ st.activeSet) (hj : j ∈ st.activeSet) :
    ‖st.fullRes i j‖ ≤ entC P := by
  have hcA := P.hcA_pos
  have h1 : 0 ≤ P.C_sp := zero_le_one.trans P.hCsp_ge1
  by_cases hij : i = j
  · subst hij
    exact (pre_diag_le hleg hi).trans (le_add_of_nonneg_right (div_nonneg h1 hcA.le))
  refine le_trans ?_ (le_add_of_nonneg_left (diagC_pos P).le)
  rw [le_div_iff₀ hcA]
  have h2 := hleg.spatial_decay i hi j hj hij
  have h3 : (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (neg_nonpos.2 Freedman.betaPar_pos.le)
  have h4 := h2.trans (mul_le_of_le_one_right h1 h3)
  have s1 := Real.sqrt_le_sqrt (hleg.A_bounds i hi).1
  have s2 := Real.sqrt_le_sqrt (hleg.A_bounds j hj).1
  unfold GlobalStageState.activeOffDiagWnorm at h4
  calc ‖st.fullRes i j‖ * P.c_A = Real.sqrt P.c_A * ‖st.fullRes i j‖ * Real.sqrt P.c_A := by
        rw [mul_right_comm, Real.mul_self_sqrt hcA.le, mul_comm]
    _ ≤ Real.sqrt ‖st.siteA i‖ * ‖st.fullRes i j‖ * Real.sqrt ‖st.siteA j‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_right s1 (norm_nonneg _)) s2 (Real.sqrt_nonneg _) (by positivity)
    _ ≤ P.C_sp := h4

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

namespace Rows

variable {R : Rows k} {co cc : ℝ} {J : ℕ → ℕ} {z : Hz k}

/-- Volume against the precision of the stored damping. -/
lemma vol_prec (hL : (z.H.L : ℝ) ≤ 4 * z.H.clock z.H.m ^ (-20 : ℝ)) (A : Finset (Torus3D z.H.L)) :
    (A.card : ℝ) * (z.H.clock z.H.m * z.H.clock z.H.m ^ (5000 : ℕ)) ≤ 64 * z.H.clock z.H.m := by
  set t := z.H.clock z.H.m
  have ht : 0 < t := z.H.clock_pos _
  have ht1 : t ≤ 1 := z.H.clock_le_one _
  have h1 : (A.card : ℝ) ≤ (z.H.L : ℝ) ^ 3 := by
    have h := Finset.card_le_univ A
    rw [card_torus3D] at h
    exact_mod_cast h
  have h2 : t ^ (-20 : ℝ) * t ^ (20 : ℕ) = 1 := by
    rw [← Real.rpow_natCast t 20, ← Real.rpow_add ht]; norm_num
  have h3 : (z.H.L : ℝ) * t ^ (20 : ℕ) ≤ 4 := by
    have h := mul_le_mul_of_nonneg_right hL (pow_nonneg ht.le 20)
    rwa [mul_assoc, h2, mul_one] at h
  have h4 : ((z.H.L : ℝ) * t ^ (20 : ℕ)) ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ (by positivity) h3 3
  have h5 : t ^ (5000 : ℕ) ≤ (t ^ (20 : ℕ)) ^ 3 := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  calc (A.card : ℝ) * (t * t ^ (5000 : ℕ)) ≤ (z.H.L : ℝ) ^ 3 * (t * (t ^ (20 : ℕ)) ^ 3) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h5 ht.le) (by positivity) (by positivity)
    _ = t * ((z.H.L : ℝ) * t ^ (20 : ℕ)) ^ 3 := by ring
    _ ≤ t * 4 ^ 3 := mul_le_mul_of_nonneg_left h4 ht.le
    _ = 64 * t := by ring

/-- **The stored damping against the exact one**, for all entries of the endpoint inverse. -/
theorem uEnt_close {σ : ℝ} (hσ : z.σ = σ) (hp : PrecSmall z.P z.H) {C_V C_Y c_Y ζ θ : ℝ}
    (hM : MaskBounds (R.inp z) (R.geo z) co cc C_V C_Y c_Y ζ θ)
    (hs : 8 * z.H.clock z.H.m ^ (5000 : ℕ) ≤ z.P.c_r) (hL : (z.H.L : ℝ) ≤ 4 * z.H.clock z.H.m ^ (-20 : ℝ))
    (hsm : 64 * z.H.clock z.H.m * entC z.P ≤ 1 / 2) (η : Torus3D z.H.L → Bool)
    (a : AuxSpace z.H.L z.H.m (R.inp z).PrivCoord (R.inp z).PrivVal) :
    ∀ᵐ E ∂(volume.restrict (Ioo z.P.u z.P.v)),
      (E ∈ Ioo z.P.u z.P.v ∧ E ∉ (repairedFinalCuts z.P z.H z.S0 (R.inp z) (R.smp z η a) : Set ℝ)) ∧
      ∀ p q, ‖(R.hz co cc J z).uEnt σ (z.H.clock z.H.m) η a E p q‖ ≤ 2 * entC z.P ∧
        (¬ R.disc co cc z (R.smp z η a) →
          ‖(R.hz co cc J z).uEnt σ (z.H.clock z.H.m) η a E p q - Bdry.finEnt R z (R.smp z η a) E p q‖ ≤
            2 * entC z.P ^ 2 * (64 * z.H.clock z.H.m)) := by
  subst hσ
  classical
  have hC := entC_nn z.P
  have ht := z.H.clock_pos z.H.m
  filter_upwards [ae_cut (repairedFinalCuts z.P z.H z.S0 (R.inp z) (R.smp z η a)) z.P.u z.P.v,
    hz_endpoint (J := J) hp hM hs η a] with E hE hEnd
  refine ⟨hE, ?_⟩
  by_cases hd : R.disc co cc z (R.smp z η a)
  · intro p q
    refine ⟨?_, fun h => absurd hd h⟩
    have h0 : p ∉ (R.hz co cc J z).A η a E := fun hi => (mem_endA.mp hi).1 hd
    unfold Horizon.uEnt
    rw [ite_eq_right fun h => h0 h.1, norm_zero]
    positivity
  obtain ⟨f1, f2, f3⟩ := final_eq hp hM _ hd hE.1 hE.2
  have hleg := repairedFinal_legal z.P z.H z.S0 (R.inp z) (R.smp z η a) hE.1 hE.2
  have hev := repairedFinal_evalE z.P z.H z.S0 (R.inp z) (R.smp z η a) hE.1 hE.2
  have hcr := z.P.hcr_pos
  have hent : ∀ i ∈ R.endA co cc z (R.smp z η a) E, ∀ j ∈ R.endA co cc z (R.smp z η a) E,
      ‖(repairedFinalState z.P z.H z.S0 (R.inp z) (R.smp z η a) E).fullRes i j‖ ≤ entC z.P := fun i hi j hj =>
    legal_ent_le hleg.2 (by rw [f2]; exact hi) (by rw [f2]; exact hj)
  have key : ∀ i ∈ R.endA co cc z (R.smp z η a) E,
      ‖(R.hz co cc J z).r η a E i -
        ((repairedFinalState z.P z.H z.S0 (R.inp z) (R.smp z η a) E).site i).rExact‖ ≤
          z.H.clock z.H.m ^ (5000 : ℕ) := by
    intro i hi
    have hiA' : i ∈ (repairedFinalState z.P z.H z.S0 (R.inp z) (R.smp z η a) E).activeSet := by rw [f2]; exact hi
    have h4 := hleg.2.r_bounds i hiA'
    have h5 := hleg.2.stored_prec i hiA'
    rw [f3 i, hleg.2.t_eq, hleg.1] at h5
    have h7 := (Complex.abs_im_le_norm _).trans h5
    rw [Complex.sub_im] at h7
    have h9 := norm_sub_norm_le (stRec z (R.T z) (R.smp z η a) z.H.m E i).rStored
      ((repairedFinalState z.P z.H z.S0 (R.inp z) (R.smp z η a) E).site i).rExact
    have := z.P.hcr_le
    have h8 : (R.hz co cc J z).r η a E i = (stRec z (R.T z) (R.smp z η a) z.H.m E i).rStored :=
      ite_eq_left ⟨hi, by linarith [(abs_le.mp h7).1, h4.1], by linarith [h4.2.2]⟩
    rw [h8]; exact h5
  have hleg' : LegalStageBoundary z.P z.H η (repairedFinalState z.P z.H z.S0 (R.inp z) (R.smp z η a) E) :=
    Eq.mp (congrArg (fun s => LegalStageBoundary z.P z.H s _) (R.smp_sign z η a)) hleg.2
  obtain ⟨e1, -, -, -, e5, -, -⟩ := legal_endpoint_implies_realize z.P z.H _ _ hleg' hleg.1 f1
  rw [hev, f2] at e5
  rw [f2] at e1
  have hvol := vol_prec hL (R.endA co cc z (R.smp z η a) E)
  have main : ∀ p ∈ R.endA co cc z (R.smp z η a) E, ∀ q ∈ R.endA co cc z (R.smp z η a) E,
      ‖((R.hz co cc J z).endOp z.σ (z.H.clock z.H.m) η a E)⁻¹ p q -
        (repairedFinalState z.P z.H z.S0 (R.inp z) (R.smp z η a) E).fullRes p q‖ ≤
          2 * entC z.P ^ 2 * (64 * z.H.clock z.H.m) := by
    intro p hp' q hq'
    obtain ⟨U, u1, u2, -⟩ := hEnd.2 ⟨p, hp'⟩
    rw [Matrix.inv_eq_right_inv u1]
    refine (inv_perturb (A := R.endA co cc z (R.smp z η a) E) (B := entC z.P)
      (ε := z.H.clock z.H.m * z.H.clock z.H.m ^ (5000 : ℕ)) e5 u2 e1 (fun i hi => ?_) (fun i hi => ?_) hent
      ((mul_le_mul_of_nonneg_right hvol hC).trans hsm) hp' hq').trans ?_
    · rw [(hz_bounds (R := R) (co := co) (cc := cc) (J := J) (z := z) (le_max_left _ (2 / z.P.c_κ))
        (le_max_right _ _)).r_off η a E i hi, mul_zero]
    · rw [ite_eq_left hi, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left (key i hi) ht.le
    · exact mul_le_mul_of_nonneg_left hvol (by positivity)
  intro p q
  unfold Horizon.uEnt Bdry.finEnt
  rw [f2]
  by_cases h : p ∈ R.endA co cc z (R.smp z η a) E ∧ q ∈ R.endA co cc z (R.smp z η a) E
  · have h1 := main p h.1 q h.2
    rw [ite_eq_left (show p ∈ (R.hz co cc J z).A η a E ∧ q ∈ (R.hz co cc J z).A η a E from h), ite_eq_left h]
    refine ⟨?_, fun _ => h1⟩
    have h2 := norm_sub_norm_le (((R.hz co cc J z).endOp z.σ (z.H.clock z.H.m) η a E)⁻¹ p q)
      ((repairedFinalState z.P z.H z.S0 (R.inp z) (R.smp z η a) E).fullRes p q)
    have h3 := hent p h.1 q h.2
    have h4 := mul_le_mul_of_nonneg_left hsm (show 0 ≤ 2 * entC z.P by positivity)
    have h5 : 2 * entC z.P ^ 2 * (64 * z.H.clock z.H.m) = 2 * entC z.P * (64 * z.H.clock z.H.m * entC z.P) := by ring
    linarith
  · rw [ite_eq_right (show ¬ (p ∈ (R.hz co cc J z).A η a E ∧ q ∈ (R.hz co cc J z).A η a E) from h), ite_eq_right h]
    refine ⟨by rw [norm_zero]; positivity, fun _ => ?_⟩
    rw [sub_zero, norm_zero]
    positivity

end Rows

/-! ### Along a run -/

/-- All entries are bounded at almost every energy. -/
def Horizon.EntBdd {L : ℕ} [NeZero L] (Rh : Horizon L) (σ u v B t : ℝ) : Prop :=
  ∀ η a p q, ∀ᵐ E ∂(volume.restrict (Ioo u v)), ‖Rh.uEnt σ t η a E p q‖ ≤ B

/-- Step approximants off the masks of `l`, for the stages `j₀ ≤ j < s`. -/
def Horizon.EntStep {L : ℕ} [NeZero L] (Rh : Horizon L) (σ u v K C ρ : ℝ) (l j₀ s : ℕ) (t : ℝ) : Prop :=
  ∀ η a p q, p ∉ Rh.mask l η a → q ∉ Rh.mask l η a → ∀ j, j₀ ≤ j → j < s →
    ∃ (S : Finset ℝ) (g : ℝ → ℂ), (S.card : ℝ) ≤ Real.exp (K * (1 + (j : ℝ)) ^ 3) ∧
      (∀ E E', Bdry.SameCell S E E' → g E = g E') ∧
      ∀ᵐ E ∂(volume.restrict (Ioo u v)), ‖Rh.uEnt σ t η a E p q - g E‖ ≤ C * ρ ^ j

/-- A property of the horizons of a run may be checked on data equal to them. -/
lemma RunSeq.of_eq {σ u v : ℝ} (F : RunSeq σ u v) {L' : ℕ → ℕ} [i : ∀ m, NeZero (L' m)] {t' : ℕ → ℝ}
    {run' : ∀ m, Horizon (L' m)} (h : F.L = L' ∧ F.t = t' ∧ HEq F.run run')
    (Q : ℕ → ∀ L : ℕ, NeZero L → ℝ → Horizon L → Prop) (hQ : ∀ᶠ m in atTop, Q m (L' m) (i m) (t' m) (run' m)) :
    ∀ᶠ m in atTop, Q m (F.L m) (F.nz m) (F.t m) (F.run m) := by
  obtain ⟨h1, h2, h3⟩ := h
  subst h1 h2
  obtain rfl := eq_of_heq h3
  exact hQ

/-- **Step approximants of the endpoint entries along one run.** -/
theorem exists_runSeq_step (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → ∃ (F : RunSeq σ (bandU a b) (bandV a b)) (st : ℕ → ℕ)
      (B K C ρ : ℝ), Tendsto st atTop atTop ∧ 0 ≤ B ∧ 0 ≤ K ∧ 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ᶠ m in atTop, ∀ η a' p q, ∀ᵐ E ∂(volume.restrict (Ioo (bandU a b) (bandV a b))),
        ‖(F.run m).uEnt σ (F.t m) η a' E p q‖ ≤ B) ∧
      ∀ l : ℕ, 1 ≤ l → ∃ j₀ : ℕ, ∀ᶠ m in atTop, ∀ η a' p q, p ∉ (F.run m).mask l η a' →
        q ∉ (F.run m).mask l η a' → ∀ j, j₀ ≤ j → j < st m →
        ∃ (S : Finset ℝ) (g : ℝ → ℂ), (S.card : ℝ) ≤ Real.exp (K * (1 + (j : ℝ)) ^ 3) ∧
          (∀ E E', Bdry.SameCell S E E' → g E = g E') ∧
          ∀ᵐ E ∂(volume.restrict (Ioo (bandU a b) (bandV a b))),
            ‖(F.run m).uEnt σ (F.t m) η a' E p q - g E‖ ≤ C * ρ ^ j := by
  obtain ⟨c, R, hR⟩ := Bdry.exists_rowsGreen ha hab hb
  obtain ⟨σ₀, hσ₀, h⟩ := R.exists_runSeq_fam one_pos Factor.one
  refine ⟨σ₀, hσ₀, fun σ hσ0 hσ => ?_⟩
  obtain ⟨F, zs, J, hF, ⟨C_V, C_Y, c_Y, ζ, θ, hM⟩, e1, -, e3, -, e5, e6, e7⟩ := h σ hσ0 hσ
  have hq0 : 0 < c.k.q := by linarith [c.k.hq_lo]
  have hρ0 := sumRho_pos c.k
  have hB0 : 0 ≤ entC (zs 0).P := entC_nn _
  have hEC : 0 ≤ Bdry.endC c.k := by
    unfold Bdry.endC Bdry.boxC
    exact add_nonneg (div_nonneg (Bdry.greenK_nonneg _) (sub_pos.2 (sumRho_lt_one _)).le) (by positivity)
  have hKC : 0 ≤ Bdry.cellC c.k * (1 + |Real.log (σ ^ 2)| + |Real.log c.k.q|) ^ 3 :=
    mul_nonneg (Bdry.cellC_nonneg _) (by positivity)
  -- smallness of the clock
  have hsmall : ∀ᶠ m in atTop, 8 * (zs m).H.clock (zs m).H.m ^ (5000 : ℕ) ≤ (zs m).P.c_r ∧
      64 * (zs m).H.clock (zs m).H.m * entC (zs m).P ≤ 1 / 2 := by
    have h1 : Tendsto (fun m => 8 * (zs m).H.clock (zs m).H.m ^ (5000 : ℕ)) atTop (𝓝 0) := by
      simpa using (e7.pow 5000).const_mul 8
    have h2 : Tendsto (fun m => 64 * (zs m).H.clock (zs m).H.m * entC (zs 0).P) atTop (𝓝 0) := by
      simpa using (e7.const_mul 64).mul_const (entC (zs 0).P)
    exact (h1.eventually_le_const (zs 0).P.hcr_pos).and (h2.eventually_le_const (by norm_num))
  refine ⟨F, fun m => (zs m).H.m, 2 * entC (zs 0).P, _, Bdry.endC c.k + 2 * entC (zs 0).P ^ 2 * 64,
    max (sumRho c.k) c.k.q, e6, by positivity, hKC, by positivity, lt_max_of_lt_left hρ0,
    max_lt (sumRho_lt_one c.k) c.k.hq_lt1, ?_, fun l hl => ?_⟩
  · refine F.of_eq hF (fun _ L i t Rh => Horizon.EntBdd (L := L) Rh σ (bandU a b) (bandV a b) (2 * entC (zs 0).P) t) ?_
    filter_upwards [hsmall] with m hm η a' p q
    have h1 := Rows.uEnt_close (J := J) (e1 m) (e3 m) (hM m) hm.1 (e5 m) hm.2 η a'
    filter_upwards [h1] with E hE
    exact (hE.2 p q).1
  · have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
    have p1 : 0 < thOrd R.fam.c_ord_cut l := Real.rpow_pos_of_pos (div_pos R.fam.hcord_pos hl0) _
    have p2 : 0 < thClr R.fam.c_clr_cut l := Real.rpow_pos_of_pos (div_pos R.fam.hcclr_pos hl0) _
    obtain ⟨j₀, hj₀⟩ := Bdry.exists_late c.k hσ0 (lt_min p1 p2)
    refine ⟨j₀, F.of_eq hF (fun m L i t Rh => Horizon.EntStep (L := L) Rh σ (bandU a b) (bandV a b) _ _ _ l j₀
      ((zs m).H.m) t) ?_⟩
    filter_upwards [hsmall] with m hm η a' p q hp hq j hj hjm
    have hd : ¬ R.disc R.fam.c_ord_cut R.fam.c_clr_cut (zs m) (R.smp (zs m) η a') := fun hd =>
      hp (Finset.mem_union_right _ (by
        change p ∈ R.mY _ _ (zs m) l _; rw [hd l]; exact Finset.mem_univ p))
    obtain ⟨S, g, s1, s2, s3⟩ := Bdry.finEnt_step R (zs m) (hR (zs m)) (e3 m) (hM m) (R.smp (zs m) η a') hjm
      (hj₀ (zs m) (e1 m) j hj).1
      (fun i hi _ => ⟨((hj₀ (zs m) (e1 m) i (hj.trans hi.le)).2).trans (min_le_left _ _),
        ((hj₀ (zs m) (e1 m) i (hj.trans hi.le)).2).trans (min_le_right _ _)⟩) hp hq
    refine ⟨S, g, s1.trans (Real.exp_le_exp.2 ?_), s2, ?_⟩
    · rw [e1 m]
      refine Bdry.cellC_pow σ hσ0 j ?_
      have h1 := sigma_sq_le_lambdaSq (zs m)
      have h0 : σ ^ 2 = (zs m).σ ^ 2 := by rw [e1 m]
      rw [h0]
      exact (mul_le_mul_of_nonneg_right h1 (pow_pos hq0 (j + 1)).le).trans ((zs m).H.clock_le_one (j + 1))
    · have h1 := Rows.uEnt_close (J := J) (e1 m) (e3 m) (hM m) hm.1 (e5 m) hm.2 η a'
      have hS : ∀ᵐ E ∂(volume.restrict (Ioo (bandU a b) (bandV a b))), E ∉ (S : Set ℝ) :=
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (S.finite_toSet.measure_zero _))
      filter_upwards [h1, hS] with E hE hES
      have h2 := (hE.2 p q).2 hd
      have h3 := s3 E hE.1.1 hE.1.2 hES
      have r1 : sumRho c.k ^ j ≤ max (sumRho c.k) c.k.q ^ j := pow_le_pow_left₀ hρ0.le (le_max_left _ _) j
      have r2 : (zs m).H.clock (zs m).H.m ≤ max (sumRho c.k) c.k.q ^ j :=
        (Bdry.clock_le_q_pow (zs m) _).trans ((pow_le_pow_of_le_one hq0.le c.k.hq_lt1.le hjm.le).trans
          (pow_le_pow_left₀ hq0.le (le_max_right _ _) j))
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h2 h3).trans ?_)
      have r3 := mul_le_mul_of_nonneg_left r1 hEC
      have r4 := mul_le_mul_of_nonneg_left r2 (show 0 ≤ 2 * entC (zs 0).P ^ 2 * 64 by positivity)
      have r5 : 2 * entC (zs m).P ^ 2 * (64 * (zs m).H.clock (zs m).H.m) =
          2 * entC (zs 0).P ^ 2 * 64 * (zs m).H.clock (zs m).H.m := by
        rw [show entC (zs m).P = entC (zs 0).P from rfl]; ring
      rw [r5, add_mul]
      linarith

end

end Anderson3D.Dens
