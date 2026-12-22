import Anderson3D.AugSweepKer

/-!
# The augmented sweep, part 7: the coefficients of a slot of a tile

One slot of a first trial, seen from a prestate which satisfies
`TilePrestateCondKI`. `coef` is the array `c` of the update `h' = h - ∑ c h h`; `ideal` is its value without a cascade.
All inputs are those of `GapAPassGScalar`, which do not use the passive bounds.

* `coef_norm`, `ideal_norm`: maximum `t^(-1/2)`.
* `coef_diff`: first and second moment of the difference, `m^6 t^(1-4a)`.
* `coef_prod`: the difference of the products with or without conjugation, `m^6 t^(1/2-4a)`. It follows from the first
  moment of the difference and the maximum.
* `ideal_mean`, `ideal_sq`: the slot moments `t^(1/2+a*)` and `t^(a*)`.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPassG
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

section Point

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T}

/-- Constant of the maximum of an entry. -/
def dispC (P : ScaleParams) (C_pre : ℝ) : ℝ :=
  max (((2 + C_pre + P.C_r) + 2 * ((C_pre + P.C_r) / P.c_A) * (2 + C_pre + P.C_r) ^ 2) / P.c_A)
    (slotGammaMaxConst P.C_r P.c_A)

/-- Constant of the moments of the difference. -/
def dispK (P : ScaleParams) (C_pre : ℝ) : ℝ :=
  4 * (4 * (C_pre + 1 + 2 * P.C_r) / P.c_A + (4 * (C_pre + 1 + 2 * P.C_r) / P.c_A) ^ 2 + 2 * dispC P C_pre +
    4 * dispC P C_pre ^ 2)

/-- Number of sites in the ball of a cascade. -/
def ballN (T : TileConfig P H s l) : ℕ := (2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3

/-- The square root of the normalization on the active sites. -/
def actA (st : TileExecState P H T) (i : Torus3D H.L) : ℂ := if i ∈ st.curSt.activeSet then st.sqrtA i else 0

/-- The coefficients of a slot. -/
def coef (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L) (ξ : Bool) (ω' : TileOmega P H T)
    (p : Torus3D H.L × Torus3D H.L) : ℂ :=
  actA st (x + p.1) * actA st (x + p.2) * stepDispC T st x ξ ω' p.1 p.2

/-- The coefficients of a slot without cascade. -/
def ideal (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L) (ξ : Bool) (ω' : TileOmega P H T)
    (p : Torus3D H.L × Torus3D H.L) : ℂ :=
  actA st (x + p.1) * actA st (x + p.2) * stepIdealC T st x ξ ω' p.1 p.2

lemma coef_sub (x : Torus3D H.L) (ξ : Bool) (ω' : TileOmega P H T) (p : Torus3D H.L × Torus3D H.L) :
    coef T st x ξ ω' p - ideal T st x ξ ω' p =
      actA st (x + p.1) * actA st (x + p.2) * (stepDispC T st x ξ ω' p.1 p.2 - stepIdealC T st x ξ ω' p.1 p.2) := by
  unfold coef ideal; ring

variable [PassFam] {A_pass C_pre : ℝ} (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre st)
  (hsm : TileStepSmallParams P H T C_pre)

include hpre

lemma actA_sq (i : Torus3D H.L) : ‖actA st i‖ ^ 2 ≤ P.C_A := by
  unfold actA
  split_ifs with hi
  · rw [sq, ← norm_mul, hpre.hsqA i hi]; exact (hpre.hA_bounds i hi).2
  · rw [norm_zero, zero_pow two_ne_zero]; exact P.hcA_pos.le.trans P.hcA_le

lemma actA_mul (i j : Torus3D H.L) : ‖actA st i * actA st j‖ ≤ P.C_A := by
  rw [norm_mul]
  nlinarith [actA_sq hpre i, actA_sq hpre j, sq_nonneg (‖actA st i‖ - ‖actA st j‖)]

omit hpre [PassFam] in
lemma dispC_pos : 0 < dispC P C_pre :=
  lt_of_lt_of_le (by norm_num) ((le_max_left (4 : ℝ) _).trans (le_max_right _ _))

lemma dispK_pos : 0 < dispK P C_pre := by
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have h1 : 0 < dispC P C_pre := dispC_pos
  unfold dispK; positivity

lemma ideal_eq {x : Torus3D H.L} (hx_act : x ∈ st.curSt.activeSet) (ξ : Bool) (ω' : TileOmega P H T)
    (p : Torus3D H.L × Torus3D H.L) :
    ideal T st x ξ ω' p =
      if p = 0 then tileSiteA T st x * (slotGamma T st x ξ (omegaNextFlip T ω' x) / (Real.sqrt T.t : ℂ)) else 0 := by
  have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
  obtain ⟨a, b⟩ := p
  unfold ideal stepIdealC
  simp only [hx_nt, ↓reduceIte, Prod.mk_eq_zero]
  split_ifs with h
  · rw [h.1, h.2, add_zero]
    unfold actA
    rw [ite_eq_left hx_act, hpre.hsqA x hx_act]
  · exact mul_zero _

include hsm

lemma idealC_norm {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet) (ξ : Bool)
    (ω' : TileOmega P H T) (a b : Torus3D H.L) :
    ‖stepIdealC T st x ξ ω' a b‖ ≤ dispC P C_pre * T.t ^ (-(1 / 2 : ℝ)) := by
  have ht0 := T.t_pos
  have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
  have hD : 0 ≤ dispC P C_pre := dispC_pos.le
  have hslot := tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r
    hx_rem hx_act
  unfold stepIdealC; simp only [hx_nt, ↓reduceIte]
  split_ifs with h0
  · rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg T.t), Real.sqrt_eq_rpow, div_eq_mul_inv,
      ← Real.rpow_neg ht0.le]
    have hγ := (hslot.2.2.2.2.2.2.2.2.2.2.2.1 ξ (omegaNextFlip T ω' x)).trans
      (mul_le_mul_of_nonneg_left (lam_le_one H) (le_trans (by norm_num) (le_max_left _ _)))
    rw [mul_one] at hγ
    exact mul_le_mul_of_nonneg_right (hγ.trans (le_max_right _ _)) (Real.rpow_nonneg ht0.le _)
  · rw [norm_zero]; positivity

lemma stepDispC_norm {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet) (ξ : Bool)
    (ω' : TileOmega P H T) (a b : Torus3D H.L) :
    ‖stepDispC T st x ξ ω' a b‖ ≤ dispC P C_pre * T.t ^ (-(1 / 2 : ℝ)) := by
  have ht0 := T.t_pos
  have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
  have hD : 0 ≤ dispC P C_pre := dispC_pos.le
  have h0 : (0 : ℝ) ≤ dispC P C_pre * T.t ^ (-(1 / 2 : ℝ)) := by positivity
  by_cases hcase : ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧
      T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true
  · obtain ⟨hnaux, hlate, hs1, hnf⟩ := hcase
    have hx_coup : (st.curSt.site x).kind = .coupled := by
      cases hk : (st.curSt.site x).kind with
      | coupled => rfl
      | auxiliary => exact absurd (Or.inl hk) hnaux
      | terminal => exact absurd hk hx_nt
    unfold stepDispC; simp only [hx_nt, hnaux, hlate, hs1, hnf, and_self, ↓reduceIte]
    have hdet := tile_cascade_det_bounds hpre hsm.ht_small hsm.ht_U hsm.hlam_r hsm.hneum_casc hsm.hneum_ord
      hx_rem hx_act hx_coup (omegaFinalSign T st.savedSign ω')
    split_ifs with hab h1 h2
    · rw [norm_zero]; exact h0
    · exact ((hdet.2.2.2.1 (Bool.eq_false_iff.mpr hab)).2.2.1 ⟨x + a, h1⟩ ⟨x + b, h2⟩).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht0.le _))
    · rw [norm_zero]; exact h0
    · rw [norm_zero]; exact h0
  · have heq : stepDispC T st x ξ ω' a b = stepIdealC T st x ξ ω' a b := by
      unfold stepDispC stepIdealC; simp only [hx_nt, ↓reduceIte]
      by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
      · simp only [haux, ↓reduceIte]; split_ifs
        · congr 1; simp [slotGamma, haux]
        · rfl
      · have hnot : ¬(T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true) := fun h => hcase ⟨haux, h⟩
        simp [haux, hnot]
    rw [heq]; exact idealC_norm hpre hsm hx_rem hx_act ξ ω' a b

lemma coef_norm {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet) (ξ : Bool)
    (ω' : TileOmega P H T) (p : Torus3D H.L × Torus3D H.L) :
    ‖coef T st x ξ ω' p‖ ≤ P.C_A * dispC P C_pre * T.t ^ (-(1 / 2 : ℝ)) := by
  unfold coef
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (actA_mul hpre _ _) (stepDispC_norm hpre hsm hx_rem hx_act ξ ω' _ _) (norm_nonneg _)
    (P.hcA_pos.le.trans P.hcA_le)

lemma ideal_norm {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet) (ξ : Bool)
    (ω' : TileOmega P H T) (p : Torus3D H.L × Torus3D H.L) :
    ‖ideal T st x ξ ω' p‖ ≤ P.C_A * dispC P C_pre * T.t ^ (-(1 / 2 : ℝ)) := by
  unfold ideal
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (actA_mul hpre _ _) (idealC_norm hpre hsm hx_rem hx_act ξ ω' _ _) (norm_nonneg _)
    (P.hcA_pos.le.trans P.hcA_le)

end Point

/-! ## The law of one slot -/

section Law

variable [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
  (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (hk : k < T.numSlots)
  (ω : TileOmega P H T)

/-- The prestate of the slot `k`. -/
abbrev slotSt : TileExecState P H T := GapAPassG.runTilePrefix T st0 initSign A_pass k ω

/-- Values of the coordinates which are not read before the slot. -/
abbrev Rest : Type :=
  (c : {c // c ∈ GapAPassG.stepRestCoords T st0 initSign A_pass k hk ω}) →
    TileVal H.L T.numSlots T.U_phys (H.m - s) c.1

/-- Their law. -/
def restW (u : Rest T st0 initSign A_pass k hk ω) : ℝ := ∏ c, (GapACond.tileP T).margin c.1 (u c)

/-- The law of the outcome of a slot: a fair sign and the unread coordinates. -/
def outW (q : Bool × Rest T st0 initSign A_pass k hk ω) : ℝ := 2⁻¹ * restW T st0 initSign A_pass k hk ω q.2

/-- The sample with the outcome `q` at the slot `k`, pivot number `idx`. -/
abbrev ov (idx : Fin (T.numSlots - k)) (q : Bool × Rest T st0 initSign A_pass k hk ω) : TileOmega P H T :=
  GapAPassG.stepOverride T st0 initSign A_pass k hk ω idx q.1 q.2

variable {T st0 initSign A_pass k hk ω}

lemma restW_nonneg (u : Rest T st0 initSign A_pass k hk ω) : 0 ≤ restW T st0 initSign A_pass k hk ω u :=
  Finset.prod_nonneg fun c _ => (GapACond.tileP T).margin_nonneg c.1 (u c)

lemma outW_nonneg (q : Bool × Rest T st0 initSign A_pass k hk ω) : 0 ≤ outW T st0 initSign A_pass k hk ω q :=
  mul_nonneg (by norm_num) (restW_nonneg q.2)

lemma restW_sum : ∑ u, restW T st0 initSign A_pass k hk ω u = 1 := by
  unfold restW
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun c _ => (GapACond.tileP T).margin_sum_one c.1

lemma outW_sum : ∑ q, outW T st0 initSign A_pass k hk ω q = 1 := by
  rw [Fintype.sum_prod_type]
  unfold outW
  simp only [← Finset.mul_sum, Fintype.sum_bool, restW_sum]
  norm_num

/-- A bound for each sign is a bound of the average. -/
lemma outW_le {X : Bool × Rest T st0 initSign A_pass k hk ω → ℝ} {B : ℝ}
    (h : ∀ ξ, ∑ u, restW T st0 initSign A_pass k hk ω u * X (ξ, u) ≤ B) :
    ∑ q, outW T st0 initSign A_pass k hk ω q * X q ≤ B := by
  rw [Fintype.sum_prod_type]
  unfold outW
  simp only [mul_assoc, ← Finset.mul_sum, Fintype.sum_bool]
  linarith [h true, h false]

variable {C_pre : ℝ} (hns : (slotSt T st0 initSign A_pass k ω).stopped = false)
  (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (slotSt T st0 initSign A_pass k ω))
  (hsm : TileStepSmallParams P H T C_pre)
  {x : Torus3D H.L} (hx_rem : x ∈ (slotSt T st0 initSign A_pass k ω).remSlots)
  (hx_act : x ∈ (slotSt T st0 initSign A_pass k ω).curSt.activeSet) (idx : Fin (T.numSlots - k))

section Avg

include hns hx_rem hx_act

lemma avgC (Φ : Bool → Bool → ℂ) :
    ∑ q, (outW T st0 initSign A_pass k hk ω q : ℂ) *
        Φ q.1 (omegaNextFlip T (ov T st0 initSign A_pass k hk ω idx q) x) =
      ((1 / 2 : ℝ) : ℂ) * ∑ ξ : Bool, ∑ f : Bool, ((Replay.flipStepWeight P.q s f : ℝ) : ℂ) * Φ ξ f := by
  have h := GapAPassG.avg_over_aux_and_rest_of_nextFlip T st0 initSign A_pass hk ω hns hx_rem hx_act idx Φ
  simp only [Complex.real_smul] at h
  rw [← h, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold outW restW
  rw [Complex.ofReal_mul, mul_assoc]

lemma avgR (Φ : Bool → Bool → ℝ) :
    ∑ q, outW T st0 initSign A_pass k hk ω q *
        Φ q.1 (omegaNextFlip T (ov T st0 initSign A_pass k hk ω idx q) x) =
      (1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f * Φ ξ f := by
  have h := GapAPassG.avg_over_aux_and_rest_of_nextFlip T st0 initSign A_pass hk ω hns hx_rem hx_act idx Φ
  simp only [smul_eq_mul] at h
  rw [← h, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold outW restW
  rw [mul_assoc]

end Avg

/-- `coef` at the outcome `q`. -/
abbrev cf (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ)
    (hk : k < T.numSlots) (ω : TileOmega P H T) (x : Torus3D H.L) (idx : Fin (T.numSlots - k))
    (q : Bool × Rest T st0 initSign A_pass k hk ω) (p : Torus3D H.L × Torus3D H.L) : ℂ :=
  coef T (slotSt T st0 initSign A_pass k ω) x q.1 (ov T st0 initSign A_pass k hk ω idx q) p

/-- `ideal` at the outcome `q`. -/
abbrev idl (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ)
    (hk : k < T.numSlots) (ω : TileOmega P H T) (x : Torus3D H.L) (idx : Fin (T.numSlots - k))
    (q : Bool × Rest T st0 initSign A_pass k hk ω) (p : Torus3D H.L × Torus3D H.L) : ℂ :=
  ideal T (slotSt T st0 initSign A_pass k ω) x q.1 (ov T st0 initSign A_pass k hk ω idx q) p

include hns hpre hsm hx_rem hx_act

/-- **First and second moment of the difference to the update without cascade.** -/
theorem coef_diff (p : Torus3D H.L × Torus3D H.L) :
    (∑ q, outW T st0 initSign A_pass k hk ω q *
        ‖cf T st0 initSign A_pass k hk ω x idx q p - idl T st0 initSign A_pass k hk ω x idx q p‖ ≤
      P.C_A * dispK P C_pre * (ballN T : ℝ) ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) ∧
    (∑ q, outW T st0 initSign A_pass k hk ω q *
        ‖cf T st0 initSign A_pass k hk ω x idx q p - idl T st0 initSign A_pass k hk ω x idx q p‖ ^ 2 ≤
      P.C_A ^ 2 * dispK P C_pre * (ballN T : ℝ) ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) := by
  have hCA : 0 ≤ P.C_A := P.hcA_pos.le.trans P.hcA_le
  have hm := fun ξ => GapAPassG.tile_cascade_error_moments st0 initSign hk ω hns hpre hsm.ht_small hsm.ht_U hsm.ht_aux
    hsm.ht_sec hsm.hlam_r hsm.hneum_casc hsm.hneum_ord hx_rem hx_act idx ξ p.1 p.2 p.1 p.2
  have hA := actA_mul hpre (x + p.1) (x + p.2)
  constructor
  · refine outW_le fun ξ => ?_
    have h1 : ∀ u, restW T st0 initSign A_pass k hk ω u *
        ‖cf T st0 initSign A_pass k hk ω x idx (ξ, u) p - idl T st0 initSign A_pass k hk ω x idx (ξ, u) p‖ ≤
        P.C_A * (restW T st0 initSign A_pass k hk ω u *
          ‖stepDispC T (slotSt T st0 initSign A_pass k ω) x ξ (ov T st0 initSign A_pass k hk ω idx (ξ, u)) p.1 p.2 -
            stepIdealC T (slotSt T st0 initSign A_pass k ω) x ξ (ov T st0 initSign A_pass k hk ω idx (ξ, u)) p.1 p.2‖) :=
      fun u => by
        unfold cf idl
        rw [coef_sub, norm_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_right hA (mul_nonneg (restW_nonneg u) (norm_nonneg _))
    refine (Finset.sum_le_sum fun u _ => h1 u).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hm ξ).1 hCA).trans_eq (by unfold dispK dispC ballN; ring)
  · refine outW_le fun ξ => ?_
    have h1 : ∀ u, restW T st0 initSign A_pass k hk ω u *
        ‖cf T st0 initSign A_pass k hk ω x idx (ξ, u) p - idl T st0 initSign A_pass k hk ω x idx (ξ, u) p‖ ^ 2 ≤
        P.C_A ^ 2 * (restW T st0 initSign A_pass k hk ω u *
          ‖stepDispC T (slotSt T st0 initSign A_pass k ω) x ξ (ov T st0 initSign A_pass k hk ω idx (ξ, u)) p.1 p.2 -
            stepIdealC T (slotSt T st0 initSign A_pass k ω) x ξ
              (ov T st0 initSign A_pass k hk ω idx (ξ, u)) p.1 p.2‖ ^ 2) :=
      fun u => by
        unfold cf idl
        rw [coef_sub, norm_mul, mul_pow, mul_left_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA 2)
          (mul_nonneg (restW_nonneg u) (sq_nonneg _))
    refine (Finset.sum_le_sum fun u _ => h1 u).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hm ξ).2.1 (sq_nonneg _)).trans_eq (by unfold dispK dispC ballN; ring)

/-- Second moment of a coefficient. -/
theorem coef_sq (p : Torus3D H.L × Torus3D H.L) :
    ∑ q, outW T st0 initSign A_pass k hk ω q * ‖cf T st0 initSign A_pass k hk ω x idx q p‖ ^ 2 ≤
      4 * P.C_A ^ 2 + 2 * (P.C_A ^ 2 * dispK P C_pre * (ballN T : ℝ) ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) := by
  have ht0 := T.t_pos
  have hd := (coef_diff (hk := hk) hns hpre hsm hx_rem hx_act idx p).2
  have hslot := tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r
    hx_rem hx_act
  have hi : ∑ q, outW T st0 initSign A_pass k hk ω q * ‖idl T st0 initSign A_pass k hk ω x idx q p‖ ^ 2 ≤
      2 * P.C_A ^ 2 := by
    unfold idl
    simp_rw [ideal_eq hpre hx_act]
    by_cases hp : p = 0
    · simp only [hp, ↓reduceIte]
      rw [avgR hns hx_rem hx_act idx (fun ξ f => ‖tileSiteA T (slotSt T st0 initSign A_pass k ω) x *
        (slotGamma T (slotSt T st0 initSign A_pass k ω) x ξ f / (Real.sqrt T.t : ℂ))‖ ^ 2)]
      have h2 := hslot.2.2.2.2.2.1
      have h3 : ∀ ξ f, ‖tileSiteA T (slotSt T st0 initSign A_pass k ω) x *
          (slotGamma T (slotSt T st0 initSign A_pass k ω) x ξ f / (Real.sqrt T.t : ℂ))‖ ^ 2 =
          ‖tileSiteA T (slotSt T st0 initSign A_pass k ω) x‖ ^ 2 / T.t *
            ‖slotGamma T (slotSt T st0 initSign A_pass k ω) x ξ f‖ ^ 2 := fun ξ f => by
        rw [norm_mul, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt ht0.le]
        ring
      simp_rw [h3]
      have h4 : (1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f *
          (‖tileSiteA T (slotSt T st0 initSign A_pass k ω) x‖ ^ 2 / T.t *
            ‖slotGamma T (slotSt T st0 initSign A_pass k ω) x ξ f‖ ^ 2) =
          ‖tileSiteA T (slotSt T st0 initSign A_pass k ω) x‖ ^ 2 / T.t *
            ((1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f *
              ‖slotGamma T (slotSt T st0 initSign A_pass k ω) x ξ f‖ ^ 2) := by
        simp only [Fintype.sum_bool]; ring
      rw [h4]
      have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
      calc _ ≤ P.C_A ^ 2 / T.t * (2 * P.w * T.t) :=
            mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hpre.hA_bounds x hx_act).2 2) ht0.le)
              h2 (by
                have h5 : ∀ f, 0 ≤ Replay.flipStepWeight P.q s f :=
                  Replay.flipStepWeight_nonneg P.hq0 P.hq_lt1 s
                exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun f _ =>
                  mul_nonneg (h5 f) (sq_nonneg _))) (by positivity)
        _ = 2 * P.C_A ^ 2 * P.w := by field_simp
        _ ≤ 2 * P.C_A ^ 2 := mul_le_of_le_one_right (by positivity) hw1
    · simp only [hp, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Finset.sum_const_zero]
      positivity
  have h6 : ∀ q, outW T st0 initSign A_pass k hk ω q * ‖cf T st0 initSign A_pass k hk ω x idx q p‖ ^ 2 ≤
      2 * (outW T st0 initSign A_pass k hk ω q * ‖idl T st0 initSign A_pass k hk ω x idx q p‖ ^ 2) +
      2 * (outW T st0 initSign A_pass k hk ω q *
        ‖cf T st0 initSign A_pass k hk ω x idx q p - idl T st0 initSign A_pass k hk ω x idx q p‖ ^ 2) := fun q => by
    have h7 := norm_add_le (idl T st0 initSign A_pass k hk ω x idx q p)
      (cf T st0 initSign A_pass k hk ω x idx q p - idl T st0 initSign A_pass k hk ω x idx q p)
    rw [add_sub_cancel] at h7
    have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
    have h9 : ‖cf T st0 initSign A_pass k hk ω x idx q p‖ ^ 2 ≤ 2 * ‖idl T st0 initSign A_pass k hk ω x idx q p‖ ^ 2 +
        2 * ‖cf T st0 initSign A_pass k hk ω x idx q p - idl T st0 initSign A_pass k hk ω x idx q p‖ ^ 2 := by
      nlinarith [sq_nonneg (‖idl T st0 initSign A_pass k hk ω x idx q p‖ -
        ‖cf T st0 initSign A_pass k hk ω x idx q p - idl T st0 initSign A_pass k hk ω x idx q p‖)]
    exact (mul_le_mul_of_nonneg_left h9 (outW_nonneg q)).trans_eq (by ring)
  refine (Finset.sum_le_sum fun q _ => h6 q).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

omit hns hsm hx_rem in
/-- `|U| + √t ≤ (C_pre + 1) t^(a*)`. -/
lemma lag_le : ‖tileDiagU T (slotSt T st0 initSign A_pass k ω) x‖ + Real.sqrt T.t ≤
    (C_pre + 1) * T.t ^ Freedman.aStarPar := by
  have h1 := hpre.hU_cap x hx_act
  have h2 : Real.sqrt T.t ≤ T.t ^ Freedman.aStarPar := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge T.t_pos T.t_le_one (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
  linarith

/-- **Mean of a coefficient**: `t^(1/2+a*)` for the pivot, `m^6 t^(1-4a)` for a cascade. -/
theorem coef_mean (p : Torus3D H.L × Torus3D H.L) :
    ‖∑ q, (outW T st0 initSign A_pass k hk ω q : ℂ) * cf T st0 initSign A_pass k hk ω x idx q p‖ ≤
      (if p = 0 then P.C_A * slotGammaMeanConst C_pre P.C_r P.c_A * (C_pre + 1) *
        T.t ^ (1 / 2 + Freedman.aStarPar) else 0) +
      P.C_A * dispK P C_pre * (ballN T : ℝ) ^ 6 * T.t ^ (1 - 4 * Freedman.aPar) := by
  have ht0 := T.t_pos
  have hs0 : 0 < Real.sqrt T.t := Real.sqrt_pos.2 ht0
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hd := (coef_diff (hk := hk) hns hpre hsm hx_rem hx_act idx p).1
  have hslot := tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r
    hx_rem hx_act
  have hsplit : ∑ q, (outW T st0 initSign A_pass k hk ω q : ℂ) * cf T st0 initSign A_pass k hk ω x idx q p =
      ∑ q, (outW T st0 initSign A_pass k hk ω q : ℂ) * idl T st0 initSign A_pass k hk ω x idx q p +
      ∑ q, (outW T st0 initSign A_pass k hk ω q : ℂ) *
        (cf T st0 initSign A_pass k hk ω x idx q p - idl T st0 initSign A_pass k hk ω x idx q p) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold idl
    simp_rw [ideal_eq hpre hx_act]
    by_cases hp : p = 0
    · simp only [hp, ↓reduceIte]
      rw [avgC hns hx_rem hx_act idx (fun ξ f => tileSiteA T (slotSt T st0 initSign A_pass k ω) x *
        (slotGamma T (slotSt T st0 initSign A_pass k ω) x ξ f / (Real.sqrt T.t : ℂ)))]
      have h4 : ((1 / 2 : ℝ) : ℂ) * ∑ ξ : Bool, ∑ f : Bool, ((Replay.flipStepWeight P.q s f : ℝ) : ℂ) *
          (tileSiteA T (slotSt T st0 initSign A_pass k ω) x *
            (slotGamma T (slotSt T st0 initSign A_pass k ω) x ξ f / (Real.sqrt T.t : ℂ))) =
          tileSiteA T (slotSt T st0 initSign A_pass k ω) x / (Real.sqrt T.t : ℂ) *
            (((1 / 2 : ℝ) : ℂ) * ∑ ξ : Bool, ∑ f : Bool, ((Replay.flipStepWeight P.q s f : ℝ) : ℂ) *
              slotGamma T (slotSt T st0 initSign A_pass k ω) x ξ f) := by
        simp only [Fintype.sum_bool]; ring
      rw [h4, norm_mul, norm_div, Complex.norm_of_nonneg hs0.le]
      have h1 := hslot.2.2.1
      have hM : 0 ≤ slotGammaMeanConst C_pre P.C_r P.c_A := zero_le_two.trans (le_max_left _ _)
      have hL := lag_le hpre hx_act
      have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
      have hCA : 0 ≤ P.C_A := P.hcA_pos.le.trans P.hcA_le
      have hts : T.t ^ Freedman.aStarPar * Real.sqrt T.t = T.t ^ (1 / 2 + Freedman.aStarPar) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]; congr 1; ring
      have hr0 : 0 ≤ T.t ^ Freedman.aStarPar := Real.rpow_nonneg ht0.le _
      calc _ ≤ P.C_A / Real.sqrt T.t * (slotGammaMeanConst C_pre P.C_r P.c_A * (1 * T.t) *
            ((C_pre + 1) * T.t ^ Freedman.aStarPar)) := by
            refine mul_le_mul (div_le_div_of_nonneg_right (hpre.hA_bounds x hx_act).2 hs0.le) (h1.trans ?_)
              (norm_nonneg _) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw1 ht0.le) hM) hL
              (by positivity) (by positivity)
        _ = P.C_A * slotGammaMeanConst C_pre P.C_r P.c_A * (C_pre + 1) *
              (T.t ^ Freedman.aStarPar * (T.t / Real.sqrt T.t)) := by ring
        _ = _ := by rw [Real.div_sqrt, hts]
    · simp only [hp, ↓reduceIte, mul_zero, Finset.sum_const_zero, norm_zero, le_refl]
  · refine (norm_sum_le _ _).trans (le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) hd)
    rw [norm_mul, Complex.norm_of_nonneg (outW_nonneg q)]

/-- **The difference of the products**, with or without conjugation: from the first moment of the difference and the
maximum. The power is `m^6 t^(1/2-4a)`. -/
theorem coef_prod {κ : ℂ →+* ℂ} (iso : ∀ z, ‖κ z‖ = ‖z‖) (p r : Torus3D H.L × Torus3D H.L) :
    ∑ q, outW T st0 initSign A_pass k hk ω q *
        ‖cf T st0 initSign A_pass k hk ω x idx q p * κ (cf T st0 initSign A_pass k hk ω x idx q r) -
          idl T st0 initSign A_pass k hk ω x idx q p * κ (idl T st0 initSign A_pass k hk ω x idx q r)‖ ≤
      2 * P.C_A ^ 2 * dispC P C_pre * dispK P C_pre * (ballN T : ℝ) ^ 6 * T.t ^ ((1 / 2 : ℝ) - 4 * Freedman.aPar) := by
  have ht0 := T.t_pos
  have hdp := (coef_diff (hk := hk) hns hpre hsm hx_rem hx_act idx p).1
  have hdr := (coef_diff (hk := hk) hns hpre hsm hx_rem hx_act idx r).1
  set M : ℝ := P.C_A * dispC P C_pre * T.t ^ (-(1 / 2 : ℝ)) with hM
  have hCA : 0 ≤ P.C_A := P.hcA_pos.le.trans P.hcA_le
  have hD : 0 ≤ dispC P C_pre := dispC_pos.le
  have hM0 : 0 ≤ M := by positivity
  have h1 : ∀ q, outW T st0 initSign A_pass k hk ω q *
      ‖cf T st0 initSign A_pass k hk ω x idx q p * κ (cf T st0 initSign A_pass k hk ω x idx q r) -
        idl T st0 initSign A_pass k hk ω x idx q p * κ (idl T st0 initSign A_pass k hk ω x idx q r)‖ ≤
      M * (outW T st0 initSign A_pass k hk ω q *
        ‖cf T st0 initSign A_pass k hk ω x idx q p - idl T st0 initSign A_pass k hk ω x idx q p‖) +
      M * (outW T st0 initSign A_pass k hk ω q *
        ‖cf T st0 initSign A_pass k hk ω x idx q r - idl T st0 initSign A_pass k hk ω x idx q r‖) := fun q => by
    have hc : ‖cf T st0 initSign A_pass k hk ω x idx q r‖ ≤ M := coef_norm hpre hsm hx_rem hx_act q.1 _ r
    have hi : ‖idl T st0 initSign A_pass k hk ω x idx q p‖ ≤ M := ideal_norm hpre hsm hx_rem hx_act q.1 _ p
    set c₁ := cf T st0 initSign A_pass k hk ω x idx q p
    set c₂ := cf T st0 initSign A_pass k hk ω x idx q r
    set i₁ := idl T st0 initSign A_pass k hk ω x idx q p
    set i₂ := idl T st0 initSign A_pass k hk ω x idx q r
    have h2 : c₁ * κ c₂ - i₁ * κ i₂ = (c₁ - i₁) * κ c₂ + i₁ * κ (c₂ - i₂) := by rw [map_sub]; ring
    have h3 : ‖c₁ * κ c₂ - i₁ * κ i₂‖ ≤ M * ‖c₁ - i₁‖ + M * ‖c₂ - i₂‖ := by
      rw [h2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, iso, iso]
      exact add_le_add ((mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans_eq (mul_comm _ _))
        (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left h3 (outW_nonneg q)).trans_eq (by ring)
  refine (Finset.sum_le_sum fun q _ => h1 q).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hdp hM0) (mul_le_mul_of_nonneg_left hdr hM0)).trans_eq ?_
  rw [show (1 / 2 : ℝ) - 4 * Freedman.aPar = -(1 / 2 : ℝ) + (1 - 4 * Freedman.aPar) by ring, Real.rpow_add ht0, hM]
  ring

/-- **Mean of a product**, main case and square case: `w A_x κ(A_x)` for the pivot, up to the lag `t^(a*)`. -/
theorem coef_mean2 {κ : ℂ →+* ℂ} (hκ : (∀ z, κ z = z) ∨ ∀ z, κ z = star z) (p r : Torus3D H.L × Torus3D H.L) :
    ‖∑ q, (outW T st0 initSign A_pass k hk ω q : ℂ) *
        (cf T st0 initSign A_pass k hk ω x idx q p * κ (cf T st0 initSign A_pass k hk ω x idx q r)) -
      (if p = 0 ∧ r = 0 then (P.w : ℂ) * (tileSiteA T (slotSt T st0 initSign A_pass k ω) x *
        κ (tileSiteA T (slotSt T st0 initSign A_pass k ω) x)) else 0)‖ ≤
      (if p = 0 ∧ r = 0 then P.C_A ^ 2 * slotGammaSecConst C_pre P.C_r P.c_A * (C_pre + 1) *
        T.t ^ Freedman.aStarPar else 0) +
      2 * P.C_A ^ 2 * dispC P C_pre * dispK P C_pre * (ballN T : ℝ) ^ 6 * T.t ^ ((1 / 2 : ℝ) - 4 * Freedman.aPar) := by
  have iso : ∀ z, ‖κ z‖ = ‖z‖ := fun z => by
    rcases hκ with h | h
    · rw [h]
    · rw [h, norm_star]
  have ht0 := T.t_pos
  have hs0 : 0 < Real.sqrt T.t := Real.sqrt_pos.2 ht0
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hd := coef_prod (hk := hk) hns hpre hsm hx_rem hx_act idx iso p r
  have hslot := tile_single_slot_gamma_and_c_moments hpre hsm.ht_small hsm.ht_U hsm.ht_aux hsm.ht_sec hsm.hlam_r
    hx_rem hx_act
  have hsplit : ∀ θ : ℂ, ∑ q, (outW T st0 initSign A_pass k hk ω q : ℂ) *
        (cf T st0 initSign A_pass k hk ω x idx q p * κ (cf T st0 initSign A_pass k hk ω x idx q r)) - θ =
      (∑ q, (outW T st0 initSign A_pass k hk ω q : ℂ) *
        (idl T st0 initSign A_pass k hk ω x idx q p * κ (idl T st0 initSign A_pass k hk ω x idx q r)) - θ) +
      ∑ q, (outW T st0 initSign A_pass k hk ω q : ℂ) *
        (cf T st0 initSign A_pass k hk ω x idx q p * κ (cf T st0 initSign A_pass k hk ω x idx q r) -
          idl T st0 initSign A_pass k hk ω x idx q p * κ (idl T st0 initSign A_pass k hk ω x idx q r)) := fun θ => by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold idl
    simp_rw [ideal_eq hpre hx_act]
    by_cases hp : p = 0 ∧ r = 0
    · simp only [hp, and_self, ↓reduceIte]
      set A := tileSiteA T (slotSt T st0 initSign A_pass k ω) x with hA
      set γ := slotGamma T (slotSt T st0 initSign A_pass k ω) x with hγ
      have hreal : κ (Real.sqrt T.t : ℂ) = (Real.sqrt T.t : ℂ) := by
        rcases hκ with h | h
        · exact h _
        · rw [h]; exact Complex.conj_ofReal _
      have hss : (Real.sqrt T.t : ℂ) * (Real.sqrt T.t : ℂ) = (T.t : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht0.le]
      have htne : (T.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
      rw [avgC hns hx_rem hx_act idx (fun ξ f => A * (γ ξ f / (Real.sqrt T.t : ℂ)) *
        κ (A * (γ ξ f / (Real.sqrt T.t : ℂ))))]
      have h3 : ∀ ξ f, A * (γ ξ f / (Real.sqrt T.t : ℂ)) * κ (A * (γ ξ f / (Real.sqrt T.t : ℂ))) =
          A * κ A / (T.t : ℂ) * (γ ξ f * κ (γ ξ f)) := fun ξ f => by
        rw [map_mul, map_div₀, hreal, ← hss]; ring
      have h4 : ((1 / 2 : ℝ) : ℂ) * ∑ ξ : Bool, ∑ f : Bool, ((Replay.flipStepWeight P.q s f : ℝ) : ℂ) *
          (A * κ A / (T.t : ℂ) * (γ ξ f * κ (γ ξ f))) - (P.w : ℂ) * (A * κ A) =
          A * κ A / (T.t : ℂ) * (((1 / 2 : ℝ) : ℂ) * ∑ ξ : Bool, ∑ f : Bool,
            ((Replay.flipStepWeight P.q s f : ℝ) : ℂ) * (γ ξ f * κ (γ ξ f)) - ((P.w * T.t : ℝ) : ℂ)) := by
        simp only [Fintype.sum_bool]; push_cast; field_simp
      simp_rw [h3]
      rw [h4, norm_mul, norm_div, norm_mul, iso, Complex.norm_of_nonneg ht0.le]
      have h5 : ‖((1 / 2 : ℝ) : ℂ) * ∑ ξ : Bool, ∑ f : Bool, ((Replay.flipStepWeight P.q s f : ℝ) : ℂ) *
          (γ ξ f * κ (γ ξ f)) - ((P.w * T.t : ℝ) : ℂ)‖ ≤ slotGammaSecConst C_pre P.C_r P.c_A * (P.w * T.t) *
            (‖tileDiagU T (slotSt T st0 initSign A_pass k ω) x‖ + Real.sqrt T.t) := by
        rcases hκ with h | h
        · simp_rw [h, ← sq]; exact hslot.2.2.2.1
        · have h6 := hslot.2.2.2.2.1
          have h7 : ((1 / 2 : ℝ) : ℂ) * ∑ ξ : Bool, ∑ f : Bool, ((Replay.flipStepWeight P.q s f : ℝ) : ℂ) *
              (γ ξ f * κ (γ ξ f)) - ((P.w * T.t : ℝ) : ℂ) =
              (((1 / 2 : ℝ) * ∑ ξ : Bool, ∑ f : Bool, Replay.flipStepWeight P.q s f * ‖γ ξ f‖ ^ 2 - P.w * T.t : ℝ) : ℂ) := by
            have h8 : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            simp_rw [h, h8]; push_cast; rfl
          rw [h7, Complex.norm_real]; exact h6
      have hM : 0 ≤ slotGammaSecConst C_pre P.C_r P.c_A := (by norm_num : (0 : ℝ) ≤ 24).trans (le_max_left _ _)
      have hL := lag_le hpre hx_act
      have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
      have hAb := (hpre.hA_bounds x hx_act).2
      calc _ ≤ P.C_A ^ 2 / T.t * (slotGammaSecConst C_pre P.C_r P.c_A * (1 * T.t) *
            ((C_pre + 1) * T.t ^ Freedman.aStarPar)) := by
            refine mul_le_mul (div_le_div_of_nonneg_right ?_ ht0.le) (h5.trans ?_) (norm_nonneg _) (by positivity)
            · rw [sq]; exact mul_le_mul hAb hAb (norm_nonneg _) ((norm_nonneg _).trans hAb)
            · exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw1 ht0.le) hM) hL
                (by positivity) (by positivity)
        _ = _ := by field_simp
    · have h0 : ∀ a b : ℂ, (if p = 0 then a else 0) * κ (if r = 0 then b else 0) = 0 := fun a b => by
        by_cases h1 : p = 0
        · have h2 : r ≠ 0 := fun h2 => hp ⟨h1, h2⟩
          simp only [h2, ↓reduceIte, map_zero, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      simp only [h0, hp, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_zero, norm_zero, le_refl]
  · refine (norm_sum_le _ _).trans (le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) hd)
    rw [norm_mul, Complex.norm_of_nonneg (outW_nonneg q)]

end Law

end

end Anderson3D.AugSweep
