import Anderson3D.AugSweepOuter

/-!
# The augmented sweep, part 26: the sum of the records of all tiles, for one sample

The sum over the tiles of a sweep, deterministic part.

* `tile_outer`, `tile_crude`: the bounds of part 25 for the committed trial of every tile of a sweep, first or retry.
* **`tiles_sq`**: for one sample, if off a set `bad` of tiles the record restricted to the box of the tile has norm at
  most `t^(a*/2) / 8`, then for every test vector bounded by one, which may depend on the sample,
  `‖∑ records f‖² ≤ c (N t^(2 a₂) + t^-40 ∑ |Q_0|)`, the last sum over `bad`.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.Multiscale
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

set_option linter.unusedSectionVars false

/-- An exponential beats every power. -/
lemma exp_pow_le {t : ℝ} (ht0 : 0 < t) :
    t ^ (-56 : ℝ) * Real.exp (-t ^ (-3 : ℝ) / 2) ≤ (Nat.factorial 19 : ℝ) * 2 ^ 19 * t := by
  have hy : 0 < t ^ (-3 : ℝ) / 2 := by positivity
  have h1 := Real.pow_div_factorial_le_exp (t ^ (-3 : ℝ) / 2) hy.le 19
  have hf : (0 : ℝ) < Nat.factorial 19 := by exact_mod_cast Nat.factorial_pos 19
  have h2 : Real.exp (-t ^ (-3 : ℝ) / 2) = (Real.exp (t ^ (-3 : ℝ) / 2))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  have h3 : (t ^ (-3 : ℝ) / 2) ^ 19 = t ^ (-57 : ℝ) / 2 ^ 19 := by
    rw [div_pow, ← Real.rpow_natCast (t ^ (-3 : ℝ)) 19, ← Real.rpow_mul ht0.le]; norm_num
  have h4 : t ^ (-56 : ℝ) = t ^ (-57 : ℝ) * t := by
    nth_rewrite 3 [← Real.rpow_one t]
    rw [← Real.rpow_add ht0]; norm_num
  rw [h2, mul_inv_le_iff₀ (Real.exp_pos _), h4]
  rw [h3] at h1
  have h5 : t ^ (-57 : ℝ) ≤ (Nat.factorial 19 : ℝ) * 2 ^ 19 * Real.exp (t ^ (-3 : ℝ) / 2) := by
    rw [div_div, div_le_iff₀ (by positivity)] at h1; linarith
  nlinarith

section Sched

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  {F : SeedFam P_priv I pSite} {A_pass : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m}
  {ω : FullOmega H.L H.m PrivCoord PrivVal} {d : ∀ k, TileDecision (sched F A_pass signOf s) k}
  {st0 : GlobalStageState H.L} {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι (Torus3D H.L) ℂ} {b C ρ₀ : ℝ}
  {κ : ℂ →+* ℂ} {bit : Torus3D H.L → ι}

/-- The remaining slots of a free run are slots of the tile. -/
lemma rem_sub_tile {l : ℕ} (T : TileConfig P H s.val l) (st1 : GlobalStageState H.L) (m : Torus3D H.L → ℝ)
    (σ : Torus3D H.L → Bool) (A : ℝ) (ω₁ : TileOmega P H T)
    (hal : (runTileFreeM T st1 m σ A T.numSlots ω₁).spatialAlarm = false) :
    ∀ n ≤ T.numSlots, ∀ x ∈ (runTileFreeM T st1 m σ A n ω₁).remSlots, x ∈ T.Q_tile := by
  intro n
  induction n with
  | zero => exact fun _ x hx => List.mem_toFinset.2 hx
  | succ n ih =>
    intro hn x hx
    obtain ⟨y, hy⟩ := stepRow_free T st1 m σ A ω₁ hal hn
    exact ih (Nat.le_of_succ_le hn) x (hy.rem_sub x hx)

/-- The box of a tile. -/
def tBox (I : SchedInp P H) (s : Fin H.m) (U : Matrix ι (Torus3D H.L) ℂ) (k : Fin (I.grid s).nT) : Finset ι :=
  boxI U (I.cfg s k false).Q_0

/-- The committed trial of a tile, first or retry: tails, slots, and its record. -/
lemma tile_trial (hc : TrialsCommitted (sched F A_pass signOf s) ω d st0)
    (hT : CommittedAll (TrialTails C) (sched F A_pass signOf s) ω d st0) (κ : ℂ →+* ℂ) (U : Matrix ι (Torus3D H.L) ℂ)
    (bit : Torus3D H.L → ι) {j : ℕ} (hj : j < (sched F A_pass signOf s).order.length) :
    ∃ (aux : Bool) (r : ℕ → TileExecState P H (I.cfg s ((sched F A_pass signOf s).order[j]) aux)),
      TrialTails C (I.cfg s ((sched F A_pass signOf s).order[j]) aux) r ∧
      (∀ n ≤ (I.cfg s ((sched F A_pass signOf s).order[j]) aux).numSlots, ∀ x ∈ (r n).remSlots,
        x ∈ (I.cfg s ((sched F A_pass signOf s).order[j]) aux).Q_tile) ∧
      (∀ n < (I.cfg s ((sched F A_pass signOf s).order[j]) aux).numSlots, ∃ x, StepRow (r n) (r (n + 1)) x) ∧
      recTile κ U bit (sched F A_pass signOf s) ω d st0 j =
        recSum κ U bit r (I.cfg s ((sched F A_pass signOf s).order[j]) aux).numSlots := by
  cases ha : (d (sched F A_pass signOf s).order[j]).accept with
  | true =>
    refine ⟨false, _, hT.first j hj ha, rem_sub_tile _ _ _ _ _ _ (hc.no_alarm j hj ha), fun n hn =>
      stepRow_free _ _ _ _ _ _ (hc.no_alarm j hj ha) hn, ?_⟩
    unfold recTile
    rw [dite_eq_left hj, ite_eq_left ha]; rfl
  | false =>
    obtain ⟨ω', hω'⟩ := Option.ne_none_iff_exists'.1 (hc.retry _ ha)
    refine ⟨true, _, hT.retry j hj ha ω' hω',
      rem_sub_tile _ _ _ _ _ _ (runTileFreeM_allAux_noAlarm _ ((sched F A_pass signOf s).hretry_aux _) _ _ _ _ _ _),
      fun n hn => stepRow_free _ _ _ _ _ _
        (runTileFreeM_allAux_noAlarm _ ((sched F A_pass signOf s).hretry_aux _) _ _ _ _ _ _) hn, ?_⟩
    unfold recTile
    rw [dite_eq_left hj, ite_eq_right (by rw [ha]; exact Bool.false_ne_true), hω']; rfl

variable (hc : TrialsCommitted (sched F A_pass signOf s) ω d st0)
  (hT : CommittedAll (TrialTails C) (sched F A_pass signOf s) ω d st0) (iso : ∀ z, ‖κ z‖ = ‖z‖) (hU : Stack U b)
  (hG : UGeo U ρ₀) (hC : 1 ≤ C) (hs : OutSmall C ρ₀ (H.clock s))

/-- The tail factor. -/
def etaT (b C t : ℝ) : ℝ := C * t ^ (-20 : ℝ) * (6 * b ^ 2 * C ^ 5 * Real.exp (-t ^ (-3 : ℝ) / 2))

include hc hT iso hU hG hC hs

theorem tile_outer {j : ℕ} (hj : j < (sched F A_pass signOf s).order.length) {i l : ι}
    (hil : ¬ (i ∈ tBox I s U ((sched F A_pass signOf s).order[j]) ∧ l ∈ tBox I s U ((sched F A_pass signOf s).order[j]))) :
    ‖recTile κ U bit (sched F A_pass signOf s) ω d st0 j i l‖ ≤ etaT b C (H.clock s) *
      (wT (I.cfg s ((sched F A_pass signOf s).order[j]) false) U i *
        wT (I.cfg s ((sched F A_pass signOf s).order[j]) false) U l) := by
  obtain ⟨aux, r, h1, h2, h3, e⟩ := tile_trial hc hT κ U bit hj
  rw [e]
  cases aux
  · exact rec_outer h1 h2 h3 iso hU hG hC hs hil
  · exact rec_outer h1 h2 h3 iso hU hG hC hs hil

omit hG in
theorem tile_crude (hrow : ∀ x z, U (bit x) z = if z = x then 1 else 0) {j : ℕ}
    (hj : j < (sched F A_pass signOf s).order.length) (B : Finset ι) :
    OpNormLe (boxM B (recTile κ U bit (sched F A_pass signOf s) ω d st0 j)) (cCr b C * C * H.clock s ^ (-20 : ℝ)) := by
  obtain ⟨aux, r, h1, h2, h3, e⟩ := tile_trial hc hT κ U bit hj
  rw [e]
  cases aux
  · exact rec_crude h1 h3 iso hU hC hs hrow B
  · exact rec_crude h1 h3 iso hU hC hs hrow B

/-- The constant of the sum over the tiles. -/
def cTil (b C : ℝ) (n₀ : ℕ) : ℝ :=
  2 * 4096 ^ 2 * n₀ + 8192 * (cCr b C * C) ^ 2 * n₀ +
    2 * (C * (6 * b ^ 2 * C ^ 5) * (b * (C * 8789) * (b * (4096 * 8789))) * ((Nat.factorial 19 : ℝ) * 2 ^ 19)) ^ 2 * n₀

/-- **The sum of the records of all tiles**, for one sample and every bounded test, off a set `bad` of tiles. -/
theorem tiles_sq (hrow : ∀ x z, U (bit x) z = if z = x then 1 else 0) {n₀ : ℕ}
    (hcol : ∀ z, (Finset.univ.filter fun i => U i z ≠ 0).card ≤ n₀) (htq : H.clock s ≤ schedTstar I.B)
    {bad : Finset (Fin (sched F A_pass signOf s).order.length)}
    (hgood : ∀ j ∉ bad, OpNormLe (boxM (tBox I s U ((sched F A_pass signOf s).order[j.1]))
      (recTile κ U bit (sched F A_pass signOf s) ω d st0 j)) (1 / 8 * H.clock s ^ (Freedman.aStarPar / 2)))
    {f : ι → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) :
    vecNormSq ((∑ j ∈ Finset.range (sched F A_pass signOf s).order.length,
      recTile κ U bit (sched F A_pass signOf s) ω d st0 j) *ᵥ f) ≤
        cTil b C n₀ * (Fintype.card (Torus3D H.L) * H.clock s ^ (2 * rateExp) + H.clock s ^ (-40 : ℝ) *
          ∑ j ∈ bad, ((I.cfg s ((sched F A_pass signOf s).order[j.1]) false).Q_0.card : ℝ)) := by
  classical
  set t := H.clock s with ht
  have ht0 : 0 < t := H.clock_pos _
  have ht1 : t ≤ 1 := H.clock_le_one _
  have hb : 1 ≤ b := hU.one_le
  have hC0 : 0 < C := by linarith
  set N : ℝ := (Fintype.card (Torus3D H.L) : ℝ) with hN
  set κ' : Fin (sched F A_pass signOf s).order.length → Fin (I.grid s).nT := fun j => (sched F A_pass signOf s).order[j.1] with hκ'
  have hinj : Function.Injective κ' := fun j j' e => Fin.ext ((colourOrder_nodup (I.color s)).getElem_inj_iff.1 e)
  set M : Fin (sched F A_pass signOf s).order.length → Matrix ι ι ℂ := fun j => recTile κ U bit (sched F A_pass signOf s) ω d st0 j with hM
  set B : Fin (sched F A_pass signOf s).order.length → Finset ι := fun j => tBox I s U (κ' j) with hB
  have hov : ∀ z, (Finset.univ.filter fun j => z ∈ (I.cfg s (κ' j) false).Q_0).card ≤ 4096 := fun z => by
    refine le_trans ?_ (Q0_overlap I s htq false z)
    refine Finset.card_le_card_of_injOn κ' (fun j hj => ?_) hinj.injOn
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩
  have hgeo : ∀ j, TileGeo (I.cfg s (κ' j) false) C := fun j => by
    obtain ⟨aux, r, h1, -⟩ := tile_trial hc hT κ U bit j.2
    have h2 := h1.geo
    cases aux
    · exact h2
    · exact ⟨h2.slot_ne, h2.slot_nodup, h2.slot_K0, h2.K0_test, h2.test_Q0, h2.slots, h2.K0_card, h2.Q0_card, h2.near,
        h2.far_test, h2.far_Q0⟩
  have hovQ : ∀ z, (Finset.univ.filter fun j => z ∈ (I.cfg s (κ' j) false).Q_tile).card ≤ 4096 := fun z => by
    refine (Finset.card_le_card fun j hj => ?_).trans (hov z)
    have h1 := (Finset.mem_filter.1 hj).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hgeo j).test_Q0 ((hgeo j).K0_test ((hgeo j).slot_K0 h1))⟩
  -- the split
  have e0 : ∑ j ∈ Finset.range (sched F A_pass signOf s).order.length, recTile κ U bit (sched F A_pass signOf s) ω d st0 j = ∑ j, M j :=
    (Fin.sum_univ_eq_sum_range (fun j => recTile κ U bit (sched F A_pass signOf s) ω d st0 j) _).symm
  have e1 : (∑ j, M j) *ᵥ f = (∑ j, boxM (B j) (M j)) *ᵥ f + (∑ j, (M j - boxM (B j) (M j))) *ᵥ f := by
    rw [← Matrix.add_mulVec, ← Finset.sum_add_distrib]
    exact congrArg (· *ᵥ f) (Finset.sum_congr rfl fun j _ => (add_sub_cancel _ _).symm)
  have hsplit : ∀ u v : ι → ℂ, vecNormSq (u + v) ≤ 2 * vecNormSq u + 2 * vecNormSq v := fun u v => by
    unfold vecNormSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := norm_add_le (u i) (v i)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := sq_nonneg (‖u i‖ - ‖v i‖)
    change ‖u i + v i‖ ^ 2 ≤ _
    nlinarith
  rw [e0, e1]
  refine (hsplit _ _).trans ?_
  -- the boxes
  set ρ : Fin (sched F A_pass signOf s).order.length → ℝ := fun j => if j ∈ bad then cCr b C * C * t ^ (-20 : ℝ) else
    1 / 8 * t ^ (Freedman.aStarPar / 2) with hρ
  have h1 := sum_box (M := M) (B := B) (ρ := ρ) (fun j => by
    by_cases hj : j ∈ bad
    · rw [hρ]; dsimp only; rw [ite_eq_left hj]
      exact tile_crude hc hT iso hU hC hs hrow j.2 _
    · rw [hρ]; dsimp only; rw [ite_eq_right hj]
      exact hgood j hj) (box_overlap hG.ne hov) hf
  have hBc : ∀ j, ((B j).card : ℝ) ≤ (I.cfg s (κ' j) false).Q_0.card * n₀ := fun j => by
    exact_mod_cast box_card hG.ne hcol _
  have hsumQ : ∑ j, ((I.cfg s (κ' j) false).Q_0.card : ℝ) ≤ 4096 * N := by
    have := sum_card_le (Q := fun j => (I.cfg s (κ' j) false).Q_0) hov
    rw [hN]; exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  have hpw : (1 / 8 * t ^ (Freedman.aStarPar / 2)) ^ 2 ≤ t ^ (2 * rateExp) := by
    have h2 : (t ^ (Freedman.aStarPar / 2)) ^ 2 = t ^ Freedman.aStarPar := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
    have h3 : t ^ Freedman.aStarPar ≤ t ^ (2 * rateExp) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by have := rateExp_pos; unfold rateExp at *; linarith)
    have h4 : 0 ≤ t ^ Freedman.aStarPar := by positivity
    rw [mul_pow, h2]; nlinarith
  have hc20 : (cCr b C * C * t ^ (-20 : ℝ)) ^ 2 = (cCr b C * C) ^ 2 * t ^ (-40 : ℝ) := by
    have h2 : (t ^ (-20 : ℝ)) ^ 2 = t ^ (-40 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
    rw [mul_pow, h2]
  set S : ℝ := ∑ j ∈ bad, ((I.cfg s (κ' j) false).Q_0.card : ℝ) with hS
  have h5 : ∑ j, ρ j ^ 2 * (B j).card ≤ 4096 * n₀ * (N * t ^ (2 * rateExp)) +
      (cCr b C * C) ^ 2 * n₀ * (t ^ (-40 : ℝ) * S) := by
    have h6 : ∀ j, ρ j ^ 2 * (B j).card ≤ t ^ (2 * rateExp) * ((I.cfg s (κ' j) false).Q_0.card * n₀) +
        if j ∈ bad then (cCr b C * C) ^ 2 * n₀ * t ^ (-40 : ℝ) * (I.cfg s (κ' j) false).Q_0.card else 0 := fun j => by
      have h7 : 0 ≤ t ^ (2 * rateExp) * ((I.cfg s (κ' j) false).Q_0.card * n₀) := by positivity
      by_cases hj : j ∈ bad
      · rw [ite_eq_left hj, hρ]; dsimp only; rw [ite_eq_left hj, hc20]
        have h9 := mul_le_mul_of_nonneg_left (hBc j) (show 0 ≤ (cCr b C * C) ^ 2 * t ^ (-40 : ℝ) by positivity)
        linarith
      · rw [ite_eq_right hj, add_zero, hρ]; dsimp only; rw [ite_eq_right hj]
        exact mul_le_mul hpw (hBc j) (Nat.cast_nonneg _) (by positivity)
    refine (Finset.sum_le_sum fun j _ => h6 j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.mul_sum]
    have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsumQ hn0) (show 0 ≤ t ^ (2 * rateExp) by positivity)
    linarith
  -- the tails
  have hw1 : ∀ j, ∑ i, wT (I.cfg s (κ' j) false) U i ≤ b * (C * t ^ (-20 : ℝ) * (8789 * t ^ (-8 : ℝ))) :=
    fun j => wT_sum (hgeo j) hU
  have hw2 := wT_tiles (T := fun j => I.cfg s (κ' j) false) hgeo (fun _ => rfl) ht0 ht1 hU hovQ
  have he0 : 0 ≤ etaT b C t := by unfold etaT; positivity
  have h6 := sum_tail (M := M) (B := B) (w := fun j => wT (I.cfg s (κ' j) false) U) he0 (fun j => wT_nn _ _)
    (by positivity) (fun j i l hil => tile_outer hc hT iso hU hG hC hs j.2 hil) hw1 hw2 hf
  set K := C * (6 * b ^ 2 * C ^ 5) * (b * (C * 8789) * (b * (4096 * 8789))) with hK
  have hK0 : 0 ≤ K := by positivity
  have h7 : etaT b C t * (b * (C * t ^ (-20 : ℝ) * (8789 * t ^ (-8 : ℝ))) * (b * ((4096 : ℕ) * (8789 * t ^ (-8 : ℝ))))) ≤
      K * ((Nat.factorial 19 : ℝ) * 2 ^ 19) * t := by
    have h8 : t ^ (-20 : ℝ) * t ^ (-20 : ℝ) * t ^ (-8 : ℝ) * t ^ (-8 : ℝ) = t ^ (-56 : ℝ) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0]; norm_num
    have h9 := mul_le_mul_of_nonneg_left (exp_pow_le ht0) hK0
    calc _ = K * (t ^ (-20 : ℝ) * t ^ (-20 : ℝ) * t ^ (-8 : ℝ) * t ^ (-8 : ℝ) * Real.exp (-t ^ (-3 : ℝ) / 2)) := by
          unfold etaT; rw [hK]; push_cast; ring
      _ ≤ _ := by rw [h8]; linarith
  have hcard : (Fintype.card ι : ℝ) ≤ N * n₀ := by
    have h8 := box_card hG.ne hcol Finset.univ
    have h9 : boxI U (Finset.univ : Finset (Torus3D H.L)) = Finset.univ :=
      Finset.eq_univ_iff_forall.2 fun i => mem_boxI.2 fun _ _ => Finset.mem_univ _
    rw [h9, Finset.card_univ, Finset.card_univ] at h8
    rw [hN]; exact_mod_cast h8
  set K' := K * ((Nat.factorial 19 : ℝ) * 2 ^ 19) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have h8 : vecNormSq ((∑ j, (M j - boxM (B j) (M j))) *ᵥ f) ≤ K' ^ 2 * n₀ * (N * t ^ (2 * rateExp)) := by
    unfold vecNormSq
    refine (Finset.sum_le_card_nsmul _ _ (K' ^ 2 * t ^ (2 * rateExp)) fun i _ => ?_).trans ?_
    · refine (pow_le_pow_left₀ (norm_nonneg _) ((h6 i).trans h7) 2).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_
      have : rateExp ≤ 1 := by
        unfold rateExp Freedman.aStarPar; norm_num [Freedman.sPar]
      push_cast; linarith
    · rw [Finset.card_univ, nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_right hcard (show 0 ≤ K' ^ 2 * t ^ (2 * rateExp) by positivity)
      linarith
  have hx0 : 0 ≤ N * t ^ (2 * rateExp) := by positivity
  have hy0 : 0 ≤ t ^ (-40 : ℝ) * S := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have p1 : 0 ≤ (cCr b C * C) ^ 2 * n₀ := by positivity
  have h9 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ (4096 : ℕ) by positivity)
  have h10 := h1.trans h9
  push_cast at h10
  unfold cTil
  rw [← hK, ← hK']
  nlinarith [mul_nonneg p1 hx0, mul_nonneg hn0 hy0, mul_nonneg (mul_nonneg (sq_nonneg K') hn0) hy0, mul_nonneg hn0 hx0]

end Sched

end

end Anderson3D.AugSweep
