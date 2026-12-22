import Anderson3D.MsdGroup
import Anderson3D.MsdTileNum

/-!
# The weight on the torus

Moment proof, step 3, on the torus.

* **`exists_vol`**: the volumes of balls on the torus, `Vol` with the constant `3375`.
* `Cw q`: the constant of the weight, `6751 * 10 ^ q`. **`exists_cuts`**: the cuts of the weight, with all properties used in a tile.
* `near_le`: the weight is at most `Cw q` on the ball of a cascade, if `6 (B + 1) R₀ ≤ R`; `scale_near`: this holds for the scale of the run.
-/

namespace Anderson3D.Msd

open Finset
open Anderson3D.AugSweep
open Anderson3D.StageState Anderson3D.OrdinaryTile
open AndersonTools
open scoped BigOperators

noncomputable section

section Torus

variable {L : ℕ} [NeZero L]

/-- A cube in a ball. -/
lemma cube_card (a : Torus3D L) {r : ℕ} (hr : r < L) {s : ℝ} (hs : 3 * (r : ℝ) ≤ s) :
    (((r + 1) ^ 3 : ℕ) : ℝ) ≤ ((univ.filter fun z => dT L z a ≤ s).card : ℝ) := by
  classical
  set f : (Fin 3 → Fin (r + 1)) → Torus3D L := fun j i => a i + ((j i : ℕ) : ZMod L) with hf
  have hinj : Function.Injective f := by
    intro j j' h
    funext i
    have h1 : ((j i : ℕ) : ZMod L) = ((j' i : ℕ) : ZMod L) := add_left_cancel (congrFun h i)
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (by have := (j i).2; omega), ZMod.val_natCast_of_lt (by have := (j' i).2; omega)] at h2
    exact Fin.ext h2
  have hsub : univ.image f ⊆ univ.filter fun z => dT L z a ≤ s := by
    intro z hz
    obtain ⟨j, -, rfl⟩ := mem_image.1 hz
    refine mem_filter.2 ⟨mem_univ _, le_trans ?_ hs⟩
    have h1 : ∀ i, ResetGeom.zmodDist (f j i) (a i) ≤ r := fun i => by
      refine (min_le_left _ _).trans ?_
      rw [show f j i - a i = ((j i : ℕ) : ZMod L) by rw [hf]; ring, ZMod.val_natCast_of_lt (by have := (j i).2; omega)]
      have := (j i).2; omega
    have h2 : ResetGeom.torusL1Dist L (f j) a ≤ 3 * r := by
      unfold ResetGeom.torusL1Dist
      refine (sum_le_sum fun i _ => h1 i).trans ?_
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    unfold dT; exact_mod_cast h2
  have h3 := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h3
  exact_mod_cast h3

/-- **The volumes of balls on the torus.** -/
theorem exists_vol (hL : 2 ≤ L) {R : ℝ} (hR : 1 ≤ R) : ∃ n : ℕ, Vol (dT L) R n (fun k => (2 ^ k * R / 3) ^ 3) 3375 := by
  classical
  have hR0 : 0 < R := by linarith
  have hex : ∃ n : ℕ, 3 * (L : ℝ) < 5 * (2 ^ n * R) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (3 * (L : ℝ)) (one_lt_two : (1 : ℝ) < 2)
    refine ⟨n, hn.trans_le ?_⟩
    have : (0 : ℝ) < 2 ^ n := by positivity
    nlinarith
  refine ⟨Nat.find hex, fun k _ => by positivity, fun k hk a => ?_, fun k hk a => ?_, fun a b => ?_⟩
  · have h1 := not_lt.1 (Nat.find_min hex hk)
    set s := 2 ^ k * R with hs
    have hs0 : 0 < s := by positivity
    have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hf : (⌊s / 3⌋₊ : ℝ) ≤ s / 3 := Nat.floor_le (by positivity)
    have hr : ⌊s / 3⌋₊ < L := by
      have : (⌊s / 3⌋₊ : ℝ) < L := by linarith
      exact_mod_cast this
    refine le_trans ?_ (cube_card a hr (show 3 * (⌊s / 3⌋₊ : ℝ) ≤ s by linarith))
    push_cast
    exact pow_le_pow_left₀ (by positivity) (Nat.lt_floor_add_one _).le 3
  · set s := 2 ^ k * R with hs
    have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    have hs1 : 1 ≤ s := by rw [hs]; nlinarith
    have hsub : (univ.filter fun z => dT L z a ≤ 2 * s) ⊆ univ.filter fun z => ResetGeom.torusL1Dist L a z ≤ ⌊2 * s⌋₊ := by
      intro z hz
      refine mem_filter.2 ⟨mem_univ _, Nat.le_floor ?_⟩
      have h1 := (mem_filter.1 hz).2
      rw [dT_met.symm] at h1
      exact h1
    have h2 : ((univ.filter fun z => dT L z a ≤ 2 * s).card : ℝ) ≤ (2 * (⌊2 * s⌋₊ : ℝ) + 1) ^ 3 := by
      exact_mod_cast (card_le_card hsub).trans (ResetGeom.card_torus_l1_ball_le a _)
    have hf : (⌊2 * s⌋₊ : ℝ) ≤ 2 * s := Nat.floor_le (by positivity)
    refine h2.trans ((pow_le_pow_left₀ (by positivity) (show 2 * (⌊2 * s⌋₊ : ℝ) + 1 ≤ 5 * s by linarith) 3).trans (le_of_eq ?_))
    ring
  · have h1 := Nat.find_spec hex
    refine lt_of_le_of_lt ?_ h1
    unfold dT
    exact_mod_cast torusL1Dist_le_three_L L a b

/-- The constant of the weight. -/
def Cw (q : ℕ) : ℝ := 6751 * 10 ^ q

lemma Cw_ge (q : ℕ) : 1 + 2 * (3375 : ℝ) ≤ Cw q ∧ 1 + 10 ^ q ≤ Cw q ∧ 2 ^ q ≤ Cw q := by
  have h1 : (1 : ℝ) ≤ 10 ^ q := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ q ≤ 10 ^ q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
  unfold Cw
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- **The cuts of the weight on the torus.** -/
theorem exists_cuts (hL : 2 ≤ L) {R : ℝ} (hR : 1 ≤ R) (p : ℕ) :
    Cuts (rhoW (dT L) R (p + 1)) (Cw (p + 1)) ∧ ∃ (n : ℕ) (Q : CutSys (Torus3D L) (Option (Fin n × Torus3D L))),
      Q.Ok (rhoW (dT L) R (p + 1)) (Cw (p + 1)) ∧ ∀ a b, rhoW (dT L) R (p + 1) a b ≤ Cw (p + 1) * Q.tot a b := by
  obtain ⟨n, hv⟩ := exists_vol hL hR
  have hR0 : 0 < R := by linarith
  obtain ⟨c1, c2, -⟩ := Cw_ge (p + 1)
  exact ⟨rhoW_cuts dT_met hv hR0 (Nat.le_add_left 1 p) (by norm_num) c1 c2, n, _,
    cutB_ok dT_met hv hR0 (Nat.le_add_left 1 p) (by norm_num) c1,
    cutB_low dT_met hv hR0 (Nat.le_add_left 1 p) (by norm_num) c1 c2⟩

end Torus

section Near

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)

/-- The weight on the ball of a cascade. -/
theorem near_le {R : ℝ} (hR : 0 < R) (hn : 6 * (((T.B_cap + 1) * T.R0 : ℕ) : ℝ) ≤ R) (q : ℕ) (x : Torus3D H.L) :
    ∀ y ∈ cascadeDispBall T, ∀ y' ∈ cascadeDispBall T, rhoW (dT H.L) R q (x + y) (x + y') ≤ Cw q := by
  intro y hy y' hy'
  have h1 : ∀ z ∈ cascadeDispBall T, dT H.L 0 z ≤ 3 * (((T.B_cap + 1) * T.R0 : ℕ) : ℝ) := fun z hz => by
    unfold dT
    exact_mod_cast (Multiscale.torusL1Dist_le_three_mul_linf H.L 0 z).trans (Nat.mul_le_mul_left 3 (mem_filter.1 hz).2)
  have e : dT H.L (x + y) (x + y') = dT H.L y y' := by
    unfold dT ResetGeom.torusL1Dist ResetGeom.zmodDist
    simp only [Pi.add_apply, add_sub_add_left_eq_sub]
  have h2 : dT H.L y y' ≤ R := by
    have h3 := dT_met.tri y 0 y'
    rw [dT_met.symm y 0] at h3
    linarith [h1 y hy, h1 y' hy']
  have h3 : (dT H.L y y' / R) ^ q ≤ 1 := pow_le_one₀ (div_nonneg (dT_met.nn _ _) hR.le) ((div_le_one hR).2 h2)
  have h4 : (1 : ℝ) ≤ 10 ^ q := one_le_pow₀ (by norm_num)
  unfold rhoW Cw
  rw [e]
  linarith

/-- The scale of the run is above the cascades. -/
lemma scale_near {B_cap : ℕ} (hcap : T.B_cap ≤ B_cap) {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ T.t)
    (hs : 12 * ((B_cap : ℝ) + 1) * τ ^ (1 / 10 ^ 20 : ℝ) ≤ 1) :
    6 * (((T.B_cap + 1) * T.R0 : ℕ) : ℝ) ≤ τ ^ (-(2 / 10 ^ 20) : ℝ) := by
  have ht0 := T.t_pos
  have h1 : (T.R0 : ℝ) ≤ 2 * τ ^ (-(1 / 10 ^ 20) : ℝ) := by
    have h2 : (T.R0 : ℝ) < T.t ^ (-Freedman.uPar) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg ht0.le _)
    have h3 : T.t ^ (-Freedman.uPar) ≤ τ ^ (-(1 / 10 ^ 20) : ℝ) := by
      have e : -Freedman.uPar = -(1 / 10 ^ 20) := by unfold Freedman.uPar; norm_num
      rw [e]; exact Real.rpow_le_rpow_of_nonpos hτ0 hτ (by norm_num)
    have h4 : 1 ≤ τ ^ (-(1 / 10 ^ 20) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ0 (hτ.trans T.t_le_one) (by norm_num)
    linarith
  have hB : (T.B_cap : ℝ) ≤ B_cap := by exact_mod_cast hcap
  set w := τ ^ (1 / 10 ^ 20 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hτ0 _
  have e1 : τ ^ (-(1 / 10 ^ 20) : ℝ) = w⁻¹ := Real.rpow_neg hτ0.le _
  have e2 : τ ^ (-(2 / 10 ^ 20) : ℝ) = w⁻¹ * w⁻¹ := by
    rw [← e1, ← Real.rpow_add hτ0]; congr 1; norm_num
  rw [e1] at h1
  rw [e2]
  push_cast
  have hwi : 0 < w⁻¹ := inv_pos.2 hw0
  have h5 : 12 * ((B_cap : ℝ) + 1) ≤ w⁻¹ := by
    rw [← one_div, le_div_iff₀ hw0]; exact hs
  calc 6 * (((T.B_cap : ℝ) + 1) * T.R0) ≤ 6 * (((B_cap : ℝ) + 1) * (2 * w⁻¹)) := by gcongr
    _ = 12 * ((B_cap : ℝ) + 1) * w⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 hwi.le

end Near

end

end Anderson3D.Msd
