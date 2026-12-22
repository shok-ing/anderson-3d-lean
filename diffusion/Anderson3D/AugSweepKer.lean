import Anderson3D.AugSweepStack
import Anderson3D.AugSweepRec
import Anderson3D.GapAPassGScalar
import Anderson3D.GapAPassMain

/-!
# The augmented sweep, part 6: the kernel of a tile state

`rawH T st = √t G` on the active sites of a tile state. If the state
satisfies the prestate condition `TilePrestateCondKI` of the finished proof (`TilePrestateCondKS` over a passive set `K`
which contains the active sites of `T.K_0`; in the run `K = passSet T st0`), then `rawH` satisfies `Ker` with entries
`K t^(1/2)`, rows `K`, fourth powers `K t^(1+δ)` and operator norm `K t^(-1/2)` (`rawH_ker`). `K = kerK P C_pre` depends
on the constants only. `tile_caps` is the result for the stacked kernel: the multipliers have norm `b^3 K t^(δ/4)`.
The passive bounds on `K` are not used. `rawH_ker_KS`, `tile_caps_KS` are the forms without a `PassFam`.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPassG
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T}

/-- The kernel `√t G` on the active sites. -/
def rawH (T : TileConfig P H s l) (st : TileExecState P H T) : Matrix (Torus3D H.L) (Torus3D H.L) ℂ := fun i j =>
  if i ∈ st.curSt.activeSet ∧ j ∈ st.curSt.activeSet then (Real.sqrt T.t : ℂ) * st.fullG i j else 0

/-- The constant of the site kernel. -/
def kerK (P : ScaleParams) (C_pre : ℝ) : ℝ :=
  1 + (C_pre + P.C_r) / P.c_A + 2 * (physColConst C_pre P.c_r P.C_r P.c_A P.C_A ^ 2 + P.C_r ^ 2) / P.c_A ^ 2 +
    (C_pre + (C_pre + P.C_r) ^ 4) / P.c_A ^ 4 + (physOpConst C_pre P.c_r P.C_r P.C_A + P.C_r) / P.c_A

section Bounds

variable [PassFam] {A_pass C_pre : ℝ} (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre st)

/-- Inverse square roots of the normalization. -/
def invA (T : TileConfig P H s l) (st : TileExecState P H T) (i : Torus3D H.L) : ℂ :=
  if i ∈ st.curSt.activeSet then (st.sqrtA i)⁻¹ else 0

/-- The diagonal term of the physical kernel. -/
def diagR (T : TileConfig P H s l) (st : TileExecState P H T) (i : Torus3D H.L) : ℂ :=
  if i ∈ st.curSt.activeSet ∧ (st.curSt.site i).kind = .coupled then (Real.sqrt T.t : ℂ) * (st.curSt.site i).rExact else 0

include hpre

lemma sqrtA_ne {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) : st.sqrtA i ≠ 0 := fun h0 => by
  have h1 := hpre.hsqA i hi
  have h2 := (hpre.hA_bounds i hi).1
  rw [← h1, h0, mul_zero, norm_zero] at h2
  exact absurd P.hcA_pos (not_lt.2 h2)

lemma invA_sq (i : Torus3D H.L) : ‖invA T st i‖ ^ 2 ≤ P.c_A⁻¹ := by
  unfold invA
  split_ifs with hi
  · rw [norm_inv, inv_pow, sq, ← norm_mul, hpre.hsqA i hi]
    exact inv_anti₀ P.hcA_pos (hpre.hA_bounds i hi).1
  · rw [norm_zero, zero_pow two_ne_zero]; exact inv_nonneg.2 P.hcA_pos.le

lemma diagR_le (i : Torus3D H.L) : ‖diagR T st i‖ ≤ P.C_r * Real.sqrt T.t := by
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  unfold diagR
  split_ifs with hi
  · rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hpre.hr_bounds i hi.1).2 (Real.sqrt_nonneg _)
  · rw [norm_zero]; positivity

lemma rawH_entry_eq (i j : Torus3D H.L) :
    rawH T st i j = invA T st i * (tilePhysH T st i j + if i = j then diagR T st i else 0) * invA T st j := by
  unfold rawH invA tilePhysH diagR
  by_cases hi : i ∈ st.curSt.activeSet
  · by_cases hj : j ∈ st.curSt.activeSet
    · have h1 := sqrtA_ne hpre hi
      have h2 := sqrtA_ne hpre hj
      simp only [hi, hj, and_self, true_and, ↓reduceIte, tilePhysW, TrialUpdates.physW, decide_eq_true_eq]
      by_cases hij : i = j
      · subst hij
        by_cases hc : (st.curSt.site i).kind = .coupled
        · simp only [hc, and_self, ↓reduceIte]; field_simp; ring
        · simp only [hc, and_false, ↓reduceIte]; field_simp; ring
      · simp only [hij, false_and, ↓reduceIte]; field_simp; ring
    · simp only [hj, and_false, ↓reduceIte, mul_zero]
  · simp only [hi, false_and, ↓reduceIte, zero_mul]

lemma rawH_norm_le (i j : Torus3D H.L) :
    ‖rawH T st i j‖ ≤ P.c_A⁻¹ * ‖tilePhysH T st i j + if i = j then diagR T st i else 0‖ := by
  rw [rawH_entry_eq hpre, norm_mul, norm_mul]
  have h1 : ‖invA T st i‖ * ‖invA T st j‖ ≤ P.c_A⁻¹ := by
    nlinarith [invA_sq hpre i, invA_sq hpre j, sq_nonneg (‖invA T st i‖ - ‖invA T st j‖)]
  calc _ = (‖invA T st i‖ * ‖invA T st j‖) * ‖tilePhysH T st i j + if i = j then diagR T st i else 0‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

lemma kerK_parts :
    0 ≤ (C_pre + P.C_r) / P.c_A ∧ 0 ≤ 2 * (physColConst C_pre P.c_r P.C_r P.c_A P.C_A ^ 2 + P.C_r ^ 2) / P.c_A ^ 2 ∧
    0 ≤ (C_pre + (C_pre + P.C_r) ^ 4) / P.c_A ^ 4 ∧ 0 ≤ (physOpConst C_pre P.c_r P.C_r P.C_A + P.C_r) / P.c_A := by
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hcA := P.hcA_pos; have hcr := P.hcr_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCA : 0 < P.C_A := lt_of_lt_of_le P.hcA_pos P.hcA_le
  unfold physOpConst
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

/-- **The site kernel of a tile state.** -/
theorem rawH_ker : Ker (rawH T st) (kerK P C_pre * Real.sqrt T.t) (kerK P C_pre)
    (kerK P C_pre * T.t ^ (1 + Freedman.deltaPar)) (kerK P C_pre / Real.sqrt T.t) := by
  have ht0 := T.t_pos; have ht1 := T.t_le_one
  have hs0 : 0 < Real.sqrt T.t := Real.sqrt_pos.2 ht0
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hcA := P.hcA_pos
  have hci : 0 ≤ P.c_A⁻¹ := inv_nonneg.2 hcA.le
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  obtain ⟨p1, p2, p3, p4⟩ := kerK_parts hpre
  have hK0 : 0 ≤ kerK P C_pre := by unfold kerK; linarith
  obtain ⟨hsym, hent, hrow, hop, _⟩ := tilePrestate_physH_analytic_bounds hpre
  have hentE : ∀ i j, ‖tilePhysH T st i j + if i = j then diagR T st i else 0‖ ≤ (C_pre + P.C_r) * Real.sqrt T.t := by
    intro i j
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add (hent i j) ?_
    split_ifs
    · exact diagR_le hpre i
    · rw [norm_zero]; positivity
  have hent' : ∀ i j, ‖rawH T st i j‖ ≤ (C_pre + P.C_r) / P.c_A * Real.sqrt T.t := fun i j =>
    (rawH_norm_le hpre i j).trans ((mul_le_mul_of_nonneg_left (hentE i j) hci).trans_eq (by ring))
  refine ⟨by positivity, hK0, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    unfold rawH
    simp only [and_comm (a := i ∈ st.curSt.activeSet)]
    rw [show st.fullG i j = st.fullG j i from congrFun (congrFun hpre.hGsym j) i]
  · exact fun i j => (hent' i j).trans (mul_le_mul_of_nonneg_right (by unfold kerK; linarith) hs0.le)
  · intro i
    have h1 : ∀ j, ‖rawH T st i j‖ ^ 2 ≤ (P.c_A⁻¹) ^ 2 * (2 * ‖tilePhysH T st i j‖ ^ 2 +
        if i = j then 2 * (P.C_r * Real.sqrt T.t) ^ 2 else 0) := fun j => by
      refine (pow_le_pow_left₀ (norm_nonneg _) (rawH_norm_le hpre i j) 2).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      split_ifs
      · have h2 := pow_le_pow_left₀ (norm_nonneg _) (diagR_le hpre i) 2
        nlinarith [sq_nonneg (‖tilePhysH T st i j‖ - ‖diagR T st i‖)]
      · rw [norm_zero, add_zero]; nlinarith [sq_nonneg ‖tilePhysH T st i j‖]
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    have h3 : (P.C_r * Real.sqrt T.t) ^ 2 ≤ P.C_r ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ht0.le]; exact mul_le_of_le_one_right (sq_nonneg _) ht1
    calc _ ≤ (P.c_A⁻¹) ^ 2 * (2 * physColConst C_pre P.c_r P.C_r P.c_A P.C_A ^ 2 + 2 * P.C_r ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hrow i) zero_le_two)
            (mul_le_mul_of_nonneg_left h3 zero_le_two)) (sq_nonneg _)
      _ = 2 * (physColConst C_pre P.c_r P.C_r P.c_A P.C_A ^ 2 + P.C_r ^ 2) / P.c_A ^ 2 := by ring
      _ ≤ _ := by unfold kerK; linarith
  · intro i
    by_cases hi : i ∈ st.curSt.activeSet
    · have htpos : 0 < T.t ^ (1 + Freedman.deltaPar) := Real.rpow_pos_of_pos ht0 _
      have ht2 : Real.sqrt T.t ^ 4 ≤ T.t ^ (1 + Freedman.deltaPar) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar; norm_num)
      have hdiag : ‖rawH T st i i‖ ^ 4 ≤ (C_pre + P.C_r) ^ 4 / P.c_A ^ 4 * T.t ^ (1 + Freedman.deltaPar) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (hent' i i) 4).trans ?_
        rw [mul_pow, div_pow]
        exact mul_le_mul_of_nonneg_left ht2 (by positivity)
      have hoff : ∑ j ∈ Finset.univ.erase i, ‖rawH T st i j‖ ^ 4 ≤
          C_pre / P.c_A ^ 4 * T.t ^ (1 + Freedman.deltaPar) := by
        have h1 : ∑ j ∈ Finset.univ.erase i, ‖rawH T st i j‖ ^ 4 ≤
            ∑ j ∈ Finset.univ.erase i, (P.c_A⁻¹) ^ 4 * ‖tilePhysH T st i j‖ ^ 4 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h2 := rawH_norm_le hpre i j
          rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm, add_zero] at h2
          exact (pow_le_pow_left₀ (norm_nonneg _) h2 4).trans_eq (mul_pow _ _ _)
        have h3 : ∑ j ∈ Finset.univ.erase i, ‖tilePhysH T st i j‖ ^ 4 =
            TrialUpdates.rowFourthSumH (tilePhysH T st) i := by
          unfold TrialUpdates.rowFourthSumH TrialUpdates.offDiagF
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]; ring
        refine h1.trans ?_
        rw [← Finset.mul_sum, h3]
        exact (mul_le_mul_of_nonneg_left (hpre.hH_cap i hi) (by positivity)).trans_eq
          (by unfold TileConfig.Hscale; ring)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      calc _ ≤ (C_pre + (C_pre + P.C_r) ^ 4) / P.c_A ^ 4 * T.t ^ (1 + Freedman.deltaPar) :=
            (add_le_add hdiag hoff).trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold kerK; linarith) htpos.le
    · rw [Finset.sum_eq_zero fun j _ => by simp [rawH, hi]]; positivity
  · have hd : ∀ i, ‖invA T st i‖ ≤ Real.sqrt P.c_A⁻¹ := fun i => Real.le_sqrt_of_sq_le (invA_sq hpre i)
    have hD := Traces.opNormLe_diagonal (invA T st) (Real.sqrt_nonneg _) hd
    have hE := Traces.opNormLe_add hop (Traces.opNormLe_diagonal (diagR T st) (by positivity) (diagR_le hpre))
    have heq : rawH T st = Matrix.diagonal (invA T st) * (tilePhysH T st + Matrix.diagonal (diagR T st)) *
        Matrix.diagonal (invA T st) := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.diagonal_apply, rawH_entry_eq hpre]
    rw [heq]
    refine Traces.opNormLe_mono (Traces.opNormLe_mul (Traces.opNormLe_mul hD hE) hD) ?_
    have hsi : Real.sqrt T.t ≤ 1 / Real.sqrt T.t := by
      rw [le_div_iff₀ hs0, Real.mul_self_sqrt ht0.le]; exact ht1
    calc _ = (Real.sqrt P.c_A⁻¹ * Real.sqrt P.c_A⁻¹) *
          (physOpConst C_pre P.c_r P.C_r P.C_A / Real.sqrt T.t + P.C_r * Real.sqrt T.t) := by ring
      _ ≤ P.c_A⁻¹ * (physOpConst C_pre P.c_r P.C_r P.C_A / Real.sqrt T.t + P.C_r * (1 / Real.sqrt T.t)) := by
          rw [Real.mul_self_sqrt hci]
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsi hCr.le)) hci
      _ = (physOpConst C_pre P.c_r P.C_r P.C_A + P.C_r) / P.c_A / Real.sqrt T.t := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by unfold kerK; linarith) hs0.le

lemma one_le_kerK : 1 ≤ kerK P C_pre := by
  obtain ⟨p1, p2, p3, p4⟩ := kerK_parts hpre
  unfold kerK; linarith

/-- **`Caps` for the stacked kernel of a tile state**, with the powers of `t`. -/
theorem tile_caps {ι : Type*} [Fintype ι] {U : Matrix ι (Torus3D H.L) ℂ} {b : ℝ} (hU : Stack U b) {κ : ℂ →+* ℂ}
    (iso : ∀ z, ‖κ z‖ = ‖z‖) (inv : ∀ z, κ (κ z) = z) (real : ∀ r : ℝ, κ (r : ℂ) = r) :
    Caps κ (U * rawH T st) (U * rawH T st * Uᵀ) (b * (kerK P C_pre * Real.sqrt T.t)) (b ^ 4 * kerK P C_pre)
      (b ^ 4 * (kerK P C_pre * T.t ^ (1 + Freedman.deltaPar)))
      (b ^ 3 * kerK P C_pre * T.t ^ (Freedman.deltaPar / 4)) (b * (kerK P C_pre / Real.sqrt T.t)) := by
  have ht0 := T.t_pos
  have hs0 : 0 < Real.sqrt T.t := Real.sqrt_pos.2 ht0
  have hK0 : 0 ≤ kerK P C_pre := zero_le_one.trans (one_le_kerK hpre)
  have hb0 : 0 ≤ b := zero_le_one.trans hU.one_le
  have h1 := (rawH_ker hpre).caps hU iso inv real fun hA => opNormLe_map iso inv hA
  have h2 : Real.sqrt (Real.sqrt (b ^ 12 * (kerK P C_pre * T.t ^ (1 + Freedman.deltaPar) *
      ((kerK P C_pre / Real.sqrt T.t) ^ 2 * kerK P C_pre)))) = b ^ 3 * kerK P C_pre * T.t ^ (Freedman.deltaPar / 4) := by
    have h3 : b ^ 12 * (kerK P C_pre * T.t ^ (1 + Freedman.deltaPar) *
        ((kerK P C_pre / Real.sqrt T.t) ^ 2 * kerK P C_pre)) =
        ((b ^ 3 * kerK P C_pre * T.t ^ (Freedman.deltaPar / 4)) ^ 2) ^ 2 := by
      have h4 : (T.t ^ (Freedman.deltaPar / 4)) ^ 4 = T.t ^ Freedman.deltaPar := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; norm_num
      rw [div_pow, Real.sq_sqrt ht0.le, Real.rpow_add ht0, Real.rpow_one,
        show ((b ^ 3 * kerK P C_pre * T.t ^ (Freedman.deltaPar / 4)) ^ 2) ^ 2 =
          b ^ 12 * kerK P C_pre ^ 4 * (T.t ^ (Freedman.deltaPar / 4)) ^ 4 by ring, h4]
      field_simp
    rw [h3, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rwa [h2] at h1

end Bounds

section KS

variable {K : Finset (Torus3D H.L)} {A_pass C_pre : ℝ}

/-- `TilePrestateCondKS` over `K` is the condition of the bounds, for a suitable family. -/
lemma exists_fam (hK : K ⊆ T.K_0) (hact : T.K_0 ∩ st.curSt.activeSet ⊆ K)
    (h : TilePrestateCondKS P H T K A_pass C_pre st) :
    ∃ F : PassFam, @TilePrestateCondKI P H s l T (F.pass T) A_pass C_pre st := by
  refine ⟨GapAPass.famOf (feedOf T ∅ fun _ => 0) K, ?_⟩
  rw [GapAPass.famOf_pass _ T hK]
  exact ⟨h, hact⟩

theorem rawH_ker_KS (hK : K ⊆ T.K_0) (hact : T.K_0 ∩ st.curSt.activeSet ⊆ K)
    (h : TilePrestateCondKS P H T K A_pass C_pre st) :
    Ker (rawH T st) (kerK P C_pre * Real.sqrt T.t) (kerK P C_pre)
      (kerK P C_pre * T.t ^ (1 + Freedman.deltaPar)) (kerK P C_pre / Real.sqrt T.t) := by
  obtain ⟨F, hF⟩ := exists_fam hK hact h
  exact rawH_ker hF

/-- `tile_caps` for `TilePrestateCondKS`. -/
theorem tile_caps_KS (hK : K ⊆ T.K_0) (hact : T.K_0 ∩ st.curSt.activeSet ⊆ K)
    (h : TilePrestateCondKS P H T K A_pass C_pre st) {ι : Type*} [Fintype ι] {U : Matrix ι (Torus3D H.L) ℂ} {b : ℝ}
    (hU : Stack U b) {κ : ℂ →+* ℂ} (iso : ∀ z, ‖κ z‖ = ‖z‖) (inv : ∀ z, κ (κ z) = z) (real : ∀ r : ℝ, κ (r : ℂ) = r) :
    Caps κ (U * rawH T st) (U * rawH T st * Uᵀ) (b * (kerK P C_pre * Real.sqrt T.t)) (b ^ 4 * kerK P C_pre)
      (b ^ 4 * (kerK P C_pre * T.t ^ (1 + Freedman.deltaPar)))
      (b ^ 3 * kerK P C_pre * T.t ^ (Freedman.deltaPar / 4)) (b * (kerK P C_pre / Real.sqrt T.t)) := by
  obtain ⟨F, hF⟩ := exists_fam hK hact h
  exact tile_caps hF hU iso inv real

end KS

end

end Anderson3D.AugSweep
