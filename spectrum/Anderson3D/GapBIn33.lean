import Anderson3D.GapALegalFormFarSum

/-!
# Part B: translation bound and volume-free sum of the far energies of all tiles

* `sum_shift_le`: `∑_z |v (z + h) - v z|² ≤ |h|₁² ‖∇v‖²`.
* `farPhi`: the energy of one tile that bounds the far part of each of its deletion steps: the
  distances of `f` to the values `v z`, `z` in the cascade range `K`, with weight `e_K + 1_Q`.
* `sum_farPhi_le`: the sum of `farPhi` over all tiles, bounded by the global split energy without a
  factor of the volume.  The tiles are any list with bounded overlap, so the same statement covers a
  whole sweep and a sweep up to one tile followed by its retry.
-/

namespace Anderson3D.GapBIn

open Anderson3D Anderson3D.GapALegal Anderson3D.GapALegalForm
open AndersonTools TrialUpdates

noncomputable section

variable {L : ℕ} [NeZero L]

/-! ## 1. Translations -/

/-- `ℓ²` norm of `v (· + h) - v`. -/
def shiftN (v : Torus3D L → ℂ) (h : Torus3D L) : ℝ :=
  ‖(WithLp.toLp 2 fun z => v (z + h) - v z : EuclideanSpace ℂ (Torus3D L))‖

lemma shiftN_sq (v : Torus3D L → ℂ) (h : Torus3D L) :
    shiftN v h ^ 2 = ∑ z, ‖v (z + h) - v z‖ ^ 2 := by
  unfold shiftN; rw [EuclideanSpace.norm_sq_eq]

lemma shiftN_nonneg (v : Torus3D L → ℂ) (h : Torus3D L) : 0 ≤ shiftN v h := norm_nonneg _

lemma shiftN_zero (v : Torus3D L → ℂ) : shiftN v 0 = 0 := by
  have h := shiftN_sq v 0
  simpa using h

lemma shiftN_add (v : Torus3D L → ℂ) (h k : Torus3D L) :
    shiftN v (h + k) ≤ shiftN v h + shiftN v k := by
  have e1 : (WithLp.toLp 2 fun z => v (z + (h + k)) - v z : EuclideanSpace ℂ (Torus3D L)) =
      WithLp.toLp 2 (fun z => v (z + h) - v z) + WithLp.toLp 2 (fun z => v (z + h + k) - v (z + h)) := by
    ext z
    change v (z + (h + k)) - v z = (v (z + h) - v z) + (v (z + h + k) - v (z + h))
    rw [add_assoc]; ring
  have e2 : ‖(WithLp.toLp 2 fun z => v (z + h + k) - v (z + h) : EuclideanSpace ℂ (Torus3D L))‖ =
      shiftN v k := by
    refine (sq_eq_sq₀ (norm_nonneg _) (shiftN_nonneg v k)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, shiftN_sq]
    exact Equiv.sum_comp (Equiv.addRight h) fun z => ‖v (z + k) - v z‖ ^ 2
  change ‖(WithLp.toLp 2 fun z => v (z + (h + k)) - v z : EuclideanSpace ℂ (Torus3D L))‖ ≤ _
  rw [e1, ← e2]
  exact norm_add_le _ _

lemma shiftN_neg (v : Torus3D L → ℂ) (h : Torus3D L) : shiftN v (-h) = shiftN v h := by
  refine (sq_eq_sq₀ (shiftN_nonneg v _) (shiftN_nonneg v h)).1 ?_
  rw [shiftN_sq, shiftN_sq, ← Equiv.sum_comp (Equiv.addRight h)]
  refine Finset.sum_congr rfl fun z _ => ?_
  change ‖v (z + h + -h) - v (z + h)‖ ^ 2 = _
  rw [add_neg_cancel_right, norm_sub_rev]

lemma shiftN_nsmul (v : Torus3D L → ℂ) (h : Torus3D L) (n : ℕ) :
    shiftN v (n • h) ≤ n * shiftN v h := by
  induction n with
  | zero => rw [zero_smul, shiftN_zero]; simp
  | succ n ih =>
    rw [succ_nsmul]
    refine (shiftN_add v _ _).trans ?_
    push_cast; linarith

lemma shiftN_basis (v : Torus3D L → ℂ) (d : Fin 3) :
    shiftN v (torusBasis L d) ≤ Real.sqrt (torusGradNormSq L v) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [shiftN_sq]
  exact Finset.sum_le_sum fun x _ =>
    Finset.single_le_sum (f := fun d => ‖v (x + torusBasis L d) - v x‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ d)

/-- One coordinate of a displacement. -/
lemma shiftN_coord (v : Torus3D L → ℂ) (d : Fin 3) (a : ZMod L) :
    shiftN v (fun j => if j = d then a else 0) ≤
      (ResetGeom.zmodDist 0 a : ℝ) * Real.sqrt (torusGradNormSq L v) := by
  have key : ∀ b : ZMod L, shiftN v (fun j => if j = d then b else 0) ≤
      (b.val : ℝ) * Real.sqrt (torusGradNormSq L v) := fun b => by
    have e : (fun j => if j = d then b else 0 : Torus3D L) = b.val • torusBasis L d := by
      funext j
      rw [Pi.smul_apply]
      unfold torusBasis
      split_ifs
      · rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      · rw [smul_zero]
    rw [e]
    exact (shiftN_nsmul v _ _).trans (mul_le_mul_of_nonneg_left (shiftN_basis v d) (Nat.cast_nonneg _))
  unfold ResetGeom.zmodDist
  rw [zero_sub, sub_zero]
  rcases min_choice (-a).val a.val with h | h
  · rw [h]
    have e : (fun j => if j = d then a else 0 : Torus3D L) = -(fun j => if j = d then -a else 0) := by
      funext j
      rw [Pi.neg_apply]
      split_ifs <;> simp
    rw [e, shiftN_neg]
    exact key _
  · rw [h]; exact key _

/-- **Translation bound**: a displacement costs its `ℓ¹` length times the gradient. -/
theorem sum_shift_le (v : Torus3D L → ℂ) (h : Torus3D L) :
    ∑ z, ‖v (z + h) - v z‖ ^ 2 ≤ dR 0 h ^ 2 * torusGradNormSq L v := by
  have hg : 0 ≤ torusGradNormSq L v :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : h = (fun j => if j = 0 then h 0 else 0) + (fun j => if j = 1 then h 1 else 0) +
      (fun j => if j = 2 then h 2 else 0) := by
    funext j
    rw [Pi.add_apply, Pi.add_apply]
    fin_cases j <;> simp
  have h1 : shiftN v h ≤ dR 0 h * Real.sqrt (torusGradNormSq L v) := by
    have h2 := shiftN_add v ((fun j => if j = 0 then h 0 else 0) + (fun j => if j = 1 then h 1 else 0))
      (fun j => if j = 2 then h 2 else 0)
    rw [← e] at h2
    have h3 := shiftN_add v (fun j => if j = 0 then h 0 else 0) (fun j => if j = 1 then h 1 else 0)
    have hd : dR 0 h = (ResetGeom.zmodDist 0 (h 0) : ℝ) + (ResetGeom.zmodDist 0 (h 1) : ℝ) +
        (ResetGeom.zmodDist 0 (h 2) : ℝ) := by
      unfold dR ResetGeom.torusL1Dist
      rw [Fin.sum_univ_three]; push_cast; rfl
    rw [hd]
    have c0 := shiftN_coord v 0 (h 0)
    have c1 := shiftN_coord v 1 (h 1)
    have c2 := shiftN_coord v 2 (h 2)
    linarith
  rw [← shiftN_sq]
  refine (pow_le_pow_left₀ (shiftN_nonneg v h) h1 2).trans (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt hg]

lemma dR_shift (z h : Torus3D L) : dR z (z + h) = dR 0 h := by
  unfold dR
  have := StageTrans.torusL1Dist_translate (0 : Torus3D L) h z
  rw [zero_add, add_comm h z] at this
  rw [this]

/-- Pairs weighted by a function of their distance. -/
theorem sum_pairs_le (v : Torus3D L → ℂ) (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x) {B : ℝ}
    (hB : ∑ h : Torus3D L, b (dR 0 h) * dR 0 h ^ 2 ≤ B) :
    ∑ z, ∑ x, b (dR z x) * ‖v x - v z‖ ^ 2 ≤ B * torusGradNormSq L v := by
  have hg : 0 ≤ torusGradNormSq L v :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : ∀ z, ∑ x, b (dR z x) * ‖v x - v z‖ ^ 2 = ∑ h, b (dR 0 h) * ‖v (z + h) - v z‖ ^ 2 := fun z => by
    rw [← Equiv.sum_comp (Equiv.addLeft z)]
    refine Finset.sum_congr rfl fun h _ => ?_
    change b (dR z (z + h)) * _ = _
    rw [dR_shift]; rfl
  rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB hg)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_shift_le v h) (hb _)

/-- Constant of the pairs at distance at most `D`. -/
def ballB (D : ℕ) : ℝ := (2 * D + 1) ^ 3 * D ^ 2

lemma ballB_nn (D : ℕ) : 0 ≤ ballB D := by unfold ballB; positivity

/-- Pairs at distance at most `D`. -/
theorem sum_ball_pairs_le (v : Torus3D L → ℂ) (D : ℕ) :
    ∑ z, ∑ x, (if dR z x ≤ D then 1 else 0) * ‖v x - v z‖ ^ 2 ≤ ballB D * torusGradNormSq L v := by
  refine sum_pairs_le v (fun r => if r ≤ (D : ℝ) then 1 else 0) (fun r => by split_ifs <;> norm_num) ?_
  have h1 : ∀ h : Torus3D L, (if dR 0 h ≤ D then (1 : ℝ) else 0) * dR 0 h ^ 2 ≤
      if dR 0 h ≤ D then (D : ℝ) ^ 2 else 0 := fun h => by
    split_ifs with hd
    · rw [one_mul]; exact pow_le_pow_left₀ (dR_nonneg _ _) hd 2
    · rw [zero_mul]
  refine (Finset.sum_le_sum fun h _ => h1 h).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold ballB
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h2 := ResetGeom.card_torus_l1_ball_le (0 : Torus3D L) D
  have e : (Finset.univ.filter fun h : Torus3D L => dR 0 h ≤ D) =
      Finset.univ.filter fun y : Torus3D L => ResetGeom.torusL1Dist L 0 y ≤ D := by
    refine Finset.filter_congr fun y _ => ?_
    unfold dR; exact Nat.cast_le
  rw [e]
  exact_mod_cast h2

/-- Constant of the exponentially weighted pairs. -/
def expB (μ : ℝ) : ℝ := (1 + 1 / (μ / 4)) ^ 2 * Zsum (μ / 2)

lemma expB_nn {μ : ℝ} (hμ : 0 < μ) : 0 ≤ expB μ :=
  mul_nonneg (sq_nonneg _) (Zsum_pos (by positivity)).le

/-- Pairs with an exponential weight. -/
theorem sum_exp_pairs_le (v : Torus3D L → ℂ) {μ : ℝ} (hμ : 0 < μ) :
    ∑ z, ∑ x, Real.exp (-(μ * dR z x)) * ‖v x - v z‖ ^ 2 ≤ expB μ * torusGradNormSq L v := by
  refine sum_pairs_le v (fun r => Real.exp (-(μ * r))) (fun r => (Real.exp_pos _).le) ?_
  have h1 : ∀ h : Torus3D L, Real.exp (-(μ * dR 0 h)) * dR 0 h ^ 2 ≤
      (1 + 1 / (μ / 4)) ^ 2 * Real.exp (-(μ / 2 * dR 0 h)) := fun h => by
    have hr := dR_nonneg 0 h
    have h2 := one_add_mul_exp_le (ν := μ / 4) (by positivity) hr
    have h3 : dR 0 h * Real.exp (-(2 * (μ / 4) * dR 0 h)) ≤
        (1 + 1 / (μ / 4)) * Real.exp (-(μ / 4 * dR 0 h)) := by
      have := Real.exp_pos (-(2 * (μ / 4) * dR 0 h)); linarith
    have h4 := pow_le_pow_left₀ (mul_nonneg hr (Real.exp_pos _).le) h3 2
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at h4
    have e1 : ((2 : ℕ) : ℝ) * -(2 * (μ / 4) * dR 0 h) = -(μ * dR 0 h) := by push_cast; ring
    have e2 : ((2 : ℕ) : ℝ) * -(μ / 4 * dR 0 h) = -(μ / 2 * dR 0 h) := by push_cast; ring
    rw [e1, e2] at h4
    linarith
  refine (Finset.sum_le_sum fun h _ => h1 h).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_exp_le (by positivity) _) (sq_nonneg _)

/-! ## 2. The energy of one tile -/

section Tiles

variable {A₀ : Finset (Torus3D L)}

open scoped Classical in
/-- Weight of a site in the far energy of a tile. -/
def farWt (μ : ℝ) (K Q : Finset (Torus3D L)) (x : Torus3D L) : ℝ :=
  expSum μ K x + if x ∈ Q then 1 else 0

lemma farWt_nn (μ : ℝ) (K Q : Finset (Torus3D L)) (x : Torus3D L) : 0 ≤ farWt μ K Q x := by
  unfold farWt
  exact add_nonneg (expSum_nonneg _ _ _) (by split_ifs <;> norm_num)

/-- **Far energy of one tile.** -/
def farPhi (μ : ℝ) (K Q : Finset (Torus3D L)) (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ)
    (v : Torus3D L → ℂ) : ℝ :=
  ∑ z ∈ K, ∑ p, farWt μ K Q (portSiteOf p) * ‖f p - v z‖ ^ 2

lemma farPhi_nn (μ : ℝ) (K Q : Finset (Torus3D L)) (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ)
    (v : Torus3D L → ℂ) : 0 ≤ farPhi μ K Q f v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (farWt_nn _ _ _ _) (sq_nonneg _)

/-- Factor of the port part of the sum over tiles. -/
def farA1 (μ Nk : ℝ) (M_ov : ℕ) : ℝ := 2 * Nk * (M_ov * Zsum μ + M_ov)

/-- Factor of the gradient part of the sum over tiles. -/
def farA2 (μ Nk : ℝ) (M_ov D : ℕ) : ℝ :=
  4 * (M_ov * ballB D + (2 * (Nk * (M_ov * expB μ)) + 2 * (Zsum μ * (M_ov * ballB D))))

/-- **Volume-free sum of the far energies of all tiles.** -/
theorem sum_farPhi_le {N M_ov D : ℕ} {μ Nk : ℝ} (hμ : 0 < μ) (hNk : 0 ≤ Nk)
    {Ka Qs : ℕ → Finset (Torus3D L)} (hsub : ∀ a < N, Ka a ⊆ Qs a)
    (hcard : ∀ a < N, ((Ka a).card : ℝ) ≤ Nk)
    (hov : ∀ x, ((Finset.range N).filter fun a => x ∈ Qs a).card ≤ M_ov)
    (hdiam : ∀ a < N, ∀ z ∈ Ka a, ∀ x ∈ Qs a, dR z x ≤ D)
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D L → ℂ) :
    ∑ a ∈ Finset.range N, farPhi μ (Ka a) (Qs a) f v ≤
      farA1 μ Nk M_ov * ∑ p, ‖f p - v (portSiteOf p)‖ ^ 2 + farA2 μ Nk M_ov D * torusGradNormSq L v := by
  classical
  have hZ := (Zsum_pos hμ).le
  have hovK : ∀ x, ((Finset.range N).filter fun a => x ∈ Ka a).card ≤ M_ov := fun x =>
    (Finset.card_le_card fun a ha => by
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, hsub a (Finset.mem_range.1 ha.1) ha.2⟩).trans (hov x)
  -- a sum over the sites of all cascade ranges
  have hK : ∀ g : Torus3D L → ℝ, (∀ z, 0 ≤ g z) →
      ∑ a ∈ Finset.range N, ∑ z ∈ Ka a, g z ≤ M_ov * ∑ z, g z := fun g hg =>
    EnergySeq.overlap_sum (N := N) Ka hovK g hg
  set G := torusGradNormSq L v with hG
  -- one tile
  have h1 : ∀ a < N, farPhi μ (Ka a) (Qs a) f v ≤
      2 * Nk * ∑ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀},
        farWt μ (Ka a) (Qs a) (portSiteOf p) * ‖f p - v (portSiteOf p)‖ ^ 2 +
      4 * ∑ z ∈ Ka a, ∑ x, farWt μ (Ka a) (Qs a) x * ‖v x - v z‖ ^ 2 := fun a ha => by
    have h2 : ∀ z ∈ Ka a, ∑ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀},
        farWt μ (Ka a) (Qs a) (portSiteOf p) * ‖f p - v z‖ ^ 2 ≤
        2 * ∑ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀},
          farWt μ (Ka a) (Qs a) (portSiteOf p) * ‖f p - v (portSiteOf p)‖ ^ 2 +
        4 * ∑ x, farWt μ (Ka a) (Qs a) x * ‖v x - v z‖ ^ 2 := fun z _ => by
      have h3 := sum_ports_le (V := (Finset.univ : Finset ({i // i ∈ A₀} ⊕ {i // i ∈ A₀})))
        (Z := Finset.univ) (fun _ _ => Finset.mem_univ _)
        (f := fun x => farWt μ (Ka a) (Qs a) x * ‖v x - v z‖ ^ 2)
        fun x => mul_nonneg (farWt_nn _ _ _ _) (sq_nonneg _)
      have h4 : ∑ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀},
          farWt μ (Ka a) (Qs a) (portSiteOf p) * ‖f p - v z‖ ^ 2 ≤
          ∑ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀},
            (2 * (farWt μ (Ka a) (Qs a) (portSiteOf p) * ‖f p - v (portSiteOf p)‖ ^ 2) +
              2 * (farWt μ (Ka a) (Qs a) (portSiteOf p) * ‖v (portSiteOf p) - v z‖ ^ 2)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have h5 := norm_add_le (f p - v (portSiteOf p)) (v (portSiteOf p) - v z)
        rw [sub_add_sub_cancel] at h5
        have h6 : ‖f p - v z‖ ^ 2 ≤ 2 * ‖f p - v (portSiteOf p)‖ ^ 2 + 2 * ‖v (portSiteOf p) - v z‖ ^ 2 := by
          have h7 := pow_le_pow_left₀ (norm_nonneg _) h5 2
          nlinarith [sq_nonneg (‖f p - v (portSiteOf p)‖ - ‖v (portSiteOf p) - v z‖)]
        have h8 := mul_le_mul_of_nonneg_left h6 (farWt_nn μ (Ka a) (Qs a) (portSiteOf p))
        linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h4
      linarith
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h3 : 0 ≤ ∑ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀},
        farWt μ (Ka a) (Qs a) (portSiteOf p) * ‖f p - v (portSiteOf p)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (farWt_nn _ _ _ _) (sq_nonneg _)
    have h4 := mul_le_mul_of_nonneg_right (hcard a ha) h3
    linarith
  -- port part
  have hw : ∀ x, ∑ a ∈ Finset.range N, farWt μ (Ka a) (Qs a) x ≤ M_ov * Zsum μ + M_ov := fun x => by
    unfold farWt
    rw [Finset.sum_add_distrib]
    refine add_le_add (sum_tiles_expSum hμ hovK x) ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hov x
  have p1 : ∑ a ∈ Finset.range N, ∑ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀},
      farWt μ (Ka a) (Qs a) (portSiteOf p) * ‖f p - v (portSiteOf p)‖ ^ 2 ≤
        (M_ov * Zsum μ + M_ov) * ∑ p, ‖f p - v (portSiteOf p)‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hw _) (sq_nonneg _)
  -- pairs inside the cascade range and the box
  have p2 : ∑ a ∈ Finset.range N, ∑ z ∈ Ka a, ∑ x ∈ Qs a, ‖v x - v z‖ ^ 2 ≤ M_ov * (ballB D * G) := by
    have g1 : ∀ a ∈ Finset.range N, ∑ z ∈ Ka a, ∑ x ∈ Qs a, ‖v x - v z‖ ^ 2 ≤
        ∑ z ∈ Ka a, ∑ x, (if dR z x ≤ D then 1 else 0) * ‖v x - v z‖ ^ 2 := fun a ha =>
      Finset.sum_le_sum fun z hz => by
        refine le_trans (Finset.sum_le_sum fun x hx => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Qs a)) fun x _ _ =>
            mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _))
        rw [ite_eq_left (hdiam a (Finset.mem_range.1 ha) z hz x hx), one_mul]
    refine (Finset.sum_le_sum g1).trans ((hK _ fun z => Finset.sum_nonneg fun x _ =>
      mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)).trans ?_)
    exact mul_le_mul_of_nonneg_left (sum_ball_pairs_le v D) (Nat.cast_nonneg _)
  -- exponential part
  have p3 : ∑ a ∈ Finset.range N, ∑ z ∈ Ka a, ∑ x, expSum μ (Ka a) x * ‖v x - v z‖ ^ 2 ≤
      2 * (Nk * (M_ov * (expB μ * G))) + 2 * (Zsum μ * (M_ov * (ballB D * G))) := by
    have g1 : ∀ a ∈ Finset.range N, ∑ z ∈ Ka a, ∑ x, expSum μ (Ka a) x * ‖v x - v z‖ ^ 2 ≤
        2 * (Nk * ∑ w ∈ Ka a, ∑ x, Real.exp (-(μ * dR w x)) * ‖v x - v w‖ ^ 2) +
          2 * (Zsum μ * ∑ z ∈ Ka a, ∑ x ∈ Qs a, ‖v x - v z‖ ^ 2) := fun a ha => by
      have ha' := Finset.mem_range.1 ha
      have g2 : ∀ z ∈ Ka a, ∑ x, expSum μ (Ka a) x * ‖v x - v z‖ ^ 2 ≤
          2 * ∑ w ∈ Ka a, ∑ x, Real.exp (-(μ * dR w x)) * ‖v x - v w‖ ^ 2 +
            2 * (Zsum μ * ∑ x ∈ Qs a, ‖v x - v z‖ ^ 2) := fun z _ => by
        have g3 : ∑ x, expSum μ (Ka a) x * ‖v x - v z‖ ^ 2 =
            ∑ w ∈ Ka a, ∑ x, Real.exp (-(μ * dR w x)) * ‖v x - v z‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          unfold expSum
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun w _ => by rw [dR_comm]
        have g4 : ∀ w ∈ Ka a, ∑ x, Real.exp (-(μ * dR w x)) * ‖v x - v z‖ ^ 2 ≤
            2 * ∑ x, Real.exp (-(μ * dR w x)) * ‖v x - v w‖ ^ 2 + 2 * (Zsum μ * ‖v w - v z‖ ^ 2) :=
          fun w _ => by
            have g5 : ∑ x, Real.exp (-(μ * dR w x)) * ‖v x - v z‖ ^ 2 ≤
                ∑ x, (2 * (Real.exp (-(μ * dR w x)) * ‖v x - v w‖ ^ 2) +
                  2 * (Real.exp (-(μ * dR w x)) * ‖v w - v z‖ ^ 2)) := by
              refine Finset.sum_le_sum fun x _ => ?_
              have h5 := norm_add_le (v x - v w) (v w - v z)
              rw [sub_add_sub_cancel] at h5
              have h6 : ‖v x - v z‖ ^ 2 ≤ 2 * ‖v x - v w‖ ^ 2 + 2 * ‖v w - v z‖ ^ 2 := by
                have h7 := pow_le_pow_left₀ (norm_nonneg _) h5 2
                nlinarith [sq_nonneg (‖v x - v w‖ - ‖v w - v z‖)]
              have h8 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (-(μ * dR w x))).le
              linarith
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul] at g5
            have g6 := mul_le_mul_of_nonneg_right (sum_exp_le hμ w) (sq_nonneg ‖v w - v z‖)
            linarith
        rw [g3]
        refine (Finset.sum_le_sum g4).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        have g7 : ∑ w ∈ Ka a, ‖v w - v z‖ ^ 2 ≤ ∑ x ∈ Qs a, ‖v x - v z‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (hsub a ha') fun _ _ _ => sq_nonneg _
        have g8 := mul_le_mul_of_nonneg_left g7 hZ
        linarith
      refine (Finset.sum_le_sum g2).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      have g9 : 0 ≤ ∑ w ∈ Ka a, ∑ x, Real.exp (-(μ * dR w x)) * ‖v x - v w‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      have g10 := mul_le_mul_of_nonneg_right (hcard a ha') g9
      linarith
    refine (Finset.sum_le_sum g1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have g11 := (hK _ fun w => Finset.sum_nonneg fun x _ =>
      mul_nonneg (Real.exp_pos (-(μ * dR w x))).le (sq_nonneg ‖v x - v w‖)).trans
        (mul_le_mul_of_nonneg_left (sum_exp_pairs_le v hμ) (Nat.cast_nonneg _))
    have g12 := mul_le_mul_of_nonneg_left g11 hNk
    have g13 := mul_le_mul_of_nonneg_left p2 hZ
    linarith
  have p4 : ∑ a ∈ Finset.range N, ∑ z ∈ Ka a, ∑ x, farWt μ (Ka a) (Qs a) x * ‖v x - v z‖ ^ 2 =
      ∑ a ∈ Finset.range N, ∑ z ∈ Ka a, ∑ x, expSum μ (Ka a) x * ‖v x - v z‖ ^ 2 +
        ∑ a ∈ Finset.range N, ∑ z ∈ Ka a, ∑ x ∈ Qs a, ‖v x - v z‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold farWt
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    congr 1
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl
  refine (Finset.sum_le_sum fun a ha => h1 a (Finset.mem_range.1 ha)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p4]
  have p5 := mul_le_mul_of_nonneg_left p1 (by positivity : 0 ≤ 2 * Nk)
  unfold farA1 farA2
  linarith

end Tiles

end

end Anderson3D.GapBIn
