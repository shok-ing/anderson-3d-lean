import Anderson3D.GapALCascData
import Anderson3D.TileScalarMoments

/-!
# Part A, channel `L`: sum of the ball energies over the slots

`sum_ball_energy_le`: the energies `localEnergyB` of the cascade balls of distinct sites add up to
at most a power of the ball volume times the energy of any splitting.
-/

namespace Anderson3D.GapALCasc

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapAL
open AndersonTools

noncomputable section

/-! ### Displacements -/

section Disp

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
lemma foldl_replicate (d : Fin 3) (sg : Bool) (n : ℕ) (acc : Torus3D L) :
    (List.replicate n (d, sg)).foldl (fun acc s => if s.2 then acc + TrialUpdates.torusBasis L s.1
      else acc - TrialUpdates.torusBasis L s.1) acc =
      acc + fun j => if j = d then (if sg then (n : ZMod L) else -(n : ZMod L)) else 0 := by
  induction n generalizing acc with
  | zero => funext j; simp
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    funext j
    cases sg <;> by_cases h : j = d <;>
      simp [h, TrialUpdates.torusBasis, Pi.add_apply, Pi.sub_apply] <;> ring

lemma exists_coord (a : ZMod L) :
    ∃ (n : ℕ) (sg : Bool), n ≤ ResetGeom.zmodDist 0 a ∧
      a = if sg then (n : ZMod L) else -(n : ZMod L) := by
  unfold ResetGeom.zmodDist
  rcases le_total (0 - a).val (a - 0).val with h | h
  · refine ⟨(0 - a).val, false, by rw [min_eq_left h], ?_⟩
    simp
  · refine ⟨(a - 0).val, true, by rw [min_eq_right h], ?_⟩
    simp

/-- Shift by `δ` costs at most `(3 r)²` gradients. -/
lemma shift_sq_sum_le (v : Torus3D L → ℂ) {r : ℕ} (δ : Torus3D L)
    (hδ : ResetGeom.torusLinfDist L 0 δ ≤ r) :
    ∑ x : Torus3D L, ‖v (x + δ) - v x‖ ^ 2 ≤
      9 * (r : ℝ) ^ 2 * TrialUpdates.torusGradNormSq L v := by
  obtain ⟨n0, s0, h0, e0⟩ := exists_coord (δ 0)
  obtain ⟨n1, s1, h1, e1⟩ := exists_coord (δ 1)
  obtain ⟨n2, s2, h2, e2⟩ := exists_coord (δ 2)
  unfold ResetGeom.torusLinfDist at hδ
  simp only [Pi.zero_apply] at hδ
  have hsteps := TrialUpdates.torus_displacement_diff_sq_sum_le v
    (List.replicate n0 ((0 : Fin 3), s0) ++ List.replicate n1 ((1 : Fin 3), s1) ++
      List.replicate n2 ((2 : Fin 3), s2))
  simp only [List.foldl_append, foldl_replicate, List.length_append, List.length_replicate] at hsteps
  have hd : ((0 : Torus3D L) + (fun j => if j = 0 then (if s0 then (n0 : ZMod L) else -(n0 : ZMod L)) else 0) +
      (fun j => if j = 1 then (if s1 then (n1 : ZMod L) else -(n1 : ZMod L)) else 0) +
      fun j => if j = 2 then (if s2 then (n2 : ZMod L) else -(n2 : ZMod L)) else 0) = δ := by
    funext j
    fin_cases j
    · simpa using e0.symm
    · simpa using e1.symm
    · simpa using e2.symm
  rw [hd] at hsteps
  refine hsteps.trans (mul_le_mul_of_nonneg_right ?_ (grad_nonneg v))
  have hl : n0 + n1 + n2 ≤ 3 * r := by omega
  have hl' : ((n0 + n1 + n2 : ℕ) : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hl
  calc ((n0 + n1 + n2 : ℕ) : ℝ) ^ 2 ≤ (3 * (r : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hl' 2
    _ = _ := by ring

/-- Differences inside balls of radius `r`, summed over all centres. -/
lemma ball_diff_sum_le (v : Torus3D L → ℂ) (r : ℕ) :
    ∑ x : Torus3D L, ∑ y : Torus3D L,
      (if ResetGeom.torusLinfDist L x y ≤ r then ‖v y - v x‖ ^ 2 else 0) ≤
      ((2 * r + 1) ^ 3 : ℕ) * (9 * (r : ℝ) ^ 2 * TrialUpdates.torusGradNormSq L v) := by
  have h1 : ∀ x : Torus3D L, ∑ y : Torus3D L,
      (if ResetGeom.torusLinfDist L x y ≤ r then ‖v y - v x‖ ^ 2 else 0) =
      ∑ δ : Torus3D L, (if ResetGeom.torusLinfDist L 0 δ ≤ r then ‖v (x + δ) - v x‖ ^ 2 else 0) :=
    fun x => (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun δ => by
      have h2 : ResetGeom.torusLinfDist L x (x + δ) = ResetGeom.torusLinfDist L 0 δ := by
        have h3 := OrdinaryTile.torusLinfDist_add_right L 0 δ
        rw [zero_add] at h3
        rw [OrdinaryTile.torusLinfDist_add_right, h3]
      simp only [Equiv.coe_addLeft, h2]).symm
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ δ : Torus3D L, ∑ x : Torus3D L,
      (if ResetGeom.torusLinfDist L 0 δ ≤ r then ‖v (x + δ) - v x‖ ^ 2 else 0) ≤
      if ResetGeom.torusLinfDist L 0 δ ≤ r then
        9 * (r : ℝ) ^ 2 * TrialUpdates.torusGradNormSq L v else 0 := fun δ => by
    split_ifs with h
    · exact shift_sq_sum_le v δ h
    · simp
  refine (Finset.sum_le_sum fun δ _ => h2 δ).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (grad_nonneg v))
  exact_mod_cast OrdinaryTile.card_torusLinfBall_le L 0 r

end Disp

/-! ### Sums over the slots -/

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Radius of the cascade balls. -/
def ballR (T : TileConfig P H s l) : ℕ := (T.B_cap + 1) * T.R0

/-- Volume bound of the cascade balls. -/
def ballN (T : TileConfig P H s l) : ℝ := ((2 * ballR T + 1) ^ 3 : ℕ)

lemma ballN_ge (T : TileConfig P H s l) : (ballR T : ℝ) + 1 ≤ ballN T := by
  unfold ballN
  have h : ballR T + 1 ≤ (2 * ballR T + 1) ^ 3 :=
    le_trans (by omega) (Nat.le_self_pow (by norm_num) (2 * ballR T + 1))
  exact_mod_cast h

lemma mem_ballPorts {T : TileConfig P H s l} {x : Torus3D H.L} {p : PortIdx T} :
    p ∈ ballPorts T x ↔ ResetGeom.torusLinfDist H.L x (portSite T p) ≤ ballR T :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

/-- A port lies in few of the balls. -/
lemma sum_ball_swap_le (T : TileConfig P H s l) {ι : Type*} [Fintype ι] (xf : ι → Torus3D H.L)
    (hinj : Function.Injective xf) (e : PortIdx T → ℝ) (he : ∀ p, 0 ≤ e p) :
    ∑ i, ∑ p ∈ ballPorts T (xf i), e p ≤ ballN T * ∑ p, e p := by
  classical
  have h1 : ∀ i, ∑ p ∈ ballPorts T (xf i), e p =
      ∑ p, if ResetGeom.torusLinfDist H.L (xf i) (portSite T p) ≤ ballR T then e p else 0 := fun i => by
    unfold ballPorts; rw [Finset.sum_filter]; rfl
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (he p)
  have h2 : (Finset.univ.filter fun i => ResetGeom.torusLinfDist H.L (xf i) (portSite T p) ≤ ballR T).card ≤
      (2 * ballR T + 1) ^ 3 := by
    rw [← Finset.card_image_of_injective _ hinj]
    refine le_trans (Finset.card_le_card fun y hy => ?_)
      (OrdinaryTile.card_torusLinfBall_le H.L (portSite T p) (ballR T))
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [OrdinaryTile.torusLinfDist_symm]
    exact (Finset.mem_filter.mp hi).2
  unfold ballN
  exact_mod_cast h2

lemma sum_fiber_le (T : TileConfig P H s l) (g : Torus3D H.L → ℝ) (hg : ∀ y, 0 ≤ g y) :
    ∑ p : PortIdx T, g (portSite T p) ≤ 2 * ∑ y, g y := by
  classical
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := portSite T), Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2], Finset.sum_const,
    nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast portSite_fiber_card_le_two T y) (hg y)

lemma ballPorts_card_le (T : TileConfig P H s l) (x : Torus3D H.L) :
    ((ballPorts T x).card : ℝ) ≤ 2 * ballN T := by
  classical
  have h := sum_fiber_le T (fun y => if ResetGeom.torusLinfDist H.L x y ≤ ballR T then (1 : ℝ) else 0)
    fun y => by split_ifs <;> norm_num
  have h1 : ((ballPorts T x).card : ℝ) =
      ∑ p : PortIdx T, if ResetGeom.torusLinfDist H.L x (portSite T p) ≤ ballR T then (1 : ℝ) else 0 := by
    unfold ballPorts; rw [Finset.card_filter]; push_cast; rfl
  rw [h1]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold ballN
  exact_mod_cast OrdinaryTile.card_torusLinfBall_le H.L x (ballR T)

/-- **Close differences.** Differences of `f` inside the balls, summed over distinct centres. -/
theorem sum_ball_diff_le (T : TileConfig P H s l) (ht1 : T.t ≤ 1) {ι : Type*} [Fintype ι]
    (xf : ι → Torus3D H.L) (hinj : Function.Injective xf) (f : PortIdx T → ℂ)
    (v : Torus3D H.L → ℂ) :
    ∑ i, ∑ p ∈ ballPorts T (xf i), ∑ q ∈ ballPorts T (xf i), ‖f p - f q‖ ^ 2 ≤
      288 * ballN T ^ 4 * tEnergy T f v := by
  classical
  have ht_pos := T.t_pos
  have hE := splitEnergy_nonneg (portSite T) (tb_pos T) f v
  obtain ⟨h1, h2, _⟩ := split_parts (portSite T) (tb_pos T) (le_refl (tEnergy T f v))
  set E := tEnergy T f v
  set n := ballN T
  set r : ℝ := (ballR T : ℝ)
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hrn : r + 1 ≤ n := ballN_ge T
  have hn1 : 1 ≤ n := by linarith
  have hgrad : TrialUpdates.torusGradNormSq H.L v ≤ E := by
    have hb : H.clock 0 * T.t ≤ 1 :=
      (mul_le_mul (H.clock_le_one 0) ht1 ht_pos.le zero_le_one).trans_eq (one_mul 1)
    exact h2.trans (mul_le_of_le_one_left hE hb)
  have hpt : ∀ i, ∑ p ∈ ballPorts T (xf i), ∑ q ∈ ballPorts T (xf i), ‖f p - f q‖ ^ 2 ≤
      16 * n * ∑ p ∈ ballPorts T (xf i), (‖f p - v (portSite T p)‖ ^ 2 +
        ‖v (portSite T p) - v (xf i)‖ ^ 2) := fun i => by
    set B := ballPorts T (xf i)
    set u : PortIdx T → ℝ := fun p => ‖f p - v (portSite T p)‖ ^ 2 + ‖v (portSite T p) - v (xf i)‖ ^ 2
    have hu : ∀ p, 0 ≤ u p := fun p => by positivity
    have h3 : ∀ p q, ‖f p - f q‖ ^ 2 ≤ 4 * u p + 4 * u q := fun p q => by
      have h4 : ‖f p - f q‖ ≤ (‖f p - v (portSite T p)‖ + ‖v (portSite T p) - v (xf i)‖) +
          (‖f q - v (portSite T q)‖ + ‖v (portSite T q) - v (xf i)‖) := by
        have e : f p - f q = ((f p - v (portSite T p)) + (v (portSite T p) - v (xf i))) -
            ((f q - v (portSite T q)) + (v (portSite T q) - v (xf i))) := by ring
        rw [e]
        exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      have h6 : ∀ a b c d : ℝ, ((a + b) + (c + d)) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) + 4 * (c ^ 2 + d ^ 2) :=
        fun a b c d => by
          nlinarith [sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg (a - c), sq_nonneg (a - d),
            sq_nonneg (b - c), sq_nonneg (b - d)]
      exact h5.trans (h6 _ _ _ _)
    refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => h3 p q).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h7 := mul_le_mul_of_nonneg_right (ballPorts_card_le T (xf i))
      (Finset.sum_nonneg fun p (_ : p ∈ B) => hu p)
    simp only [u, Finset.sum_add_distrib] at h7 ⊢
    linarith
  refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  have h8 : ∑ i, ∑ p ∈ ballPorts T (xf i), ‖f p - v (portSite T p)‖ ^ 2 ≤ n * E :=
    (sum_ball_swap_le T xf hinj _ fun p => sq_nonneg _).trans
      (mul_le_mul_of_nonneg_left h1 (by linarith))
  have h9 : ∑ i, ∑ p ∈ ballPorts T (xf i), ‖v (portSite T p) - v (xf i)‖ ^ 2 ≤
      2 * (n * (9 * r ^ 2 * E)) := by
    have h10 : ∀ i, ∑ p ∈ ballPorts T (xf i), ‖v (portSite T p) - v (xf i)‖ ^ 2 ≤
        2 * ∑ y, (if ResetGeom.torusLinfDist H.L (xf i) y ≤ ballR T then ‖v y - v (xf i)‖ ^ 2 else 0) :=
      fun i => by
        refine le_trans (le_of_eq ?_) (sum_fiber_le T (fun y =>
          if ResetGeom.torusLinfDist H.L (xf i) y ≤ ballR T then ‖v y - v (xf i)‖ ^ 2 else 0)
          fun y => by split_ifs <;> positivity)
        unfold ballPorts; rw [Finset.sum_filter]; rfl
    refine (Finset.sum_le_sum fun i _ => h10 i).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h11 : ∑ i, ∑ y, (if ResetGeom.torusLinfDist H.L (xf i) y ≤ ballR T then ‖v y - v (xf i)‖ ^ 2 else 0) ≤
        ∑ x, ∑ y, (if ResetGeom.torusLinfDist H.L x y ≤ ballR T then ‖v y - v x‖ ^ 2 else 0) := by
      rw [← Finset.sum_image (s := Finset.univ) (g := xf) (f := fun x => ∑ y,
        (if ResetGeom.torusLinfDist H.L x y ≤ ballR T then ‖v y - v x‖ ^ 2 else 0))
        fun a _ b _ h => hinj h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
        Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
    refine (h11.trans (ball_diff_sum_le v (ballR T))).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad (by positivity)) (by linarith)
  have h12 := mul_le_mul_of_nonneg_left (add_le_add h8 h9) (by positivity : 0 ≤ 16 * n)
  refine h12.trans ?_
  have h13 : 1 + 18 * r ^ 2 ≤ 18 * n ^ 2 := by nlinarith
  have h14 := mul_le_mul_of_nonneg_left h13 (by positivity : 0 ≤ 16 * n ^ 2 * E)
  calc _ = 16 * n ^ 2 * E * (1 + 18 * r ^ 2) := by ring
    _ ≤ _ := h14
    _ = _ := by ring

/-- **Ball energies summed over the slots.** -/
theorem sum_ball_energy_le {T : TileConfig P H s l} {C_pre : ℝ} {st : TileExecState P H T}
    (hpre : PortPre T st C_pre) (hbr : BroadN T C_pre st) (ht1 : T.t ≤ 1)
    {ι : Type*} [Fintype ι] (xf : ι → Torus3D H.L) (hinj : Function.Injective xf)
    (f : PortIdx T → ℂ) (v : Torus3D H.L → ℂ) :
    ∑ i, TrialUpdates.localEnergyB (TrialUpdates.entryF (tilePortT T st)) (ballPorts T (xf i)) f ≤
      (cKB P C_pre + 288) * ballN T ^ 4 * tEnergy T f v := by
  have hE := splitEnergy_nonneg (portSite T) (tb_pos T) f v
  have hKB := cKB_pos P (lt_of_lt_of_le one_pos hpre.hC_ge1)
  have hn1 : 1 ≤ ballN T := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) (ballR T)]) (ballN_ge T)
  unfold TrialUpdates.localEnergyB
  rw [Finset.sum_add_distrib]
  have h1 := sum_ball_swap_le T xf hinj
    (fun p => TrialUpdates.localEdgeEnergy (TrialUpdates.entryF (tilePortT T st)) f p)
    fun p => edge_nonneg (fun _ _ => sq_nonneg _) f p
  have h2 : ∑ p, TrialUpdates.localEdgeEnergy (TrialUpdates.entryF (tilePortT T st)) f p ≤
      cKB P C_pre * tEnergy T f v := by
    refine le_trans (le_of_eq ?_) (hpre.edge_sum hbr f v)
    unfold TrialUpdates.localEdgeEnergy
    rw [Finset.sum_comm]
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  have h4 := sum_ball_diff_le T ht1 xf hinj f v
  have h5 : ballN T ≤ ballN T ^ 4 := le_self_pow₀ hn1 (by norm_num)
  have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ cKB P C_pre * tEnergy T f v)
  linarith

/-- The volume bound is a small negative power of `t`. -/
lemma ballN_le {T : TileConfig P H s l} (ht1 : T.t ≤ 1) {B_cap : ℕ} (hB_le : T.B_cap ≤ B_cap)
    {C_B : ℝ} (hCB : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B) :
    ballN T ≤ C_B * T.t ^ (-3 * Freedman.uPar) := by
  have ht_pos := T.t_pos
  have hge1 : (1 : ℝ) ≤ T.t ^ (-Freedman.uPar) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
  have hR0 : (T.R0 : ℝ) ≤ 2 * T.t ^ (-Freedman.uPar) := by
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg ht_pos.le (-Freedman.uPar))
    unfold TileConfig.R0; linarith
  have hB_r : (T.B_cap : ℝ) ≤ (B_cap : ℝ) := by exact_mod_cast hB_le
  have hlin : (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ≤ (4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar) := by
    have h1 : ((T.B_cap : ℝ) + 1) * T.R0 ≤ ((B_cap : ℝ) + 1) * (2 * T.t ^ (-Freedman.uPar)) :=
      mul_le_mul (by linarith) hR0 (Nat.cast_nonneg _) (by positivity)
    linarith
  have h0 : ballN T = (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ^ 3 := by
    unfold ballN ballR; push_cast; rfl
  rw [h0]
  calc _ ≤ ((4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar)) ^ 3 := pow_le_pow_left₀ (by positivity) hlin 3
    _ = (4 * (B_cap : ℝ) + 5) ^ 3 * T.t ^ (-3 * Freedman.uPar) := by
        rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 3, ← Real.rpow_mul ht_pos.le]
        congr 2; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg ht_pos.le _)

/-- Constant of the slot sum. -/
def cVarC (P : ScaleParams) (C_pre C_8 C_cross C_B C_casc : ℝ) : ℝ :=
  cCascV P C_pre C_8 C_cross C_B C_casc * (cKB P C_pre + (cKB P C_pre + 288) * C_B ^ 4)

/-- **Slot sum of the averaged squares**, for distinct sites `xf i` with the bound of
`casc_avg_sq_le`. -/
theorem casc_slot_sum_le {B_cap : ℕ} {T : TileConfig P H s l}
    {C_pre C_8 C_cross C_B C_casc : ℝ} {st : TileExecState P H T}
    (hpre : PortPre T st C_pre) (hbr : BroadN T C_pre st) (ht1 : T.t ≤ 1)
    (hB_le : T.B_cap ≤ B_cap) (hCB1 : 1 ≤ C_B) (hCB : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B)
    {ι : Type*} [Fintype ι] (xf : ι → Torus3D H.L) (hinj : Function.Injective xf)
    (hx : ∀ i, xf i ∈ T.Q_0) (b : PortIdx T → ℂ) (V : ι → ℝ)
    (hV : ∀ i, V i ≤ cCascV P C_pre C_8 C_cross C_B C_casc *
      (T.t ^ Freedman.sPar * TrialUpdates.localEdgeEnergy (TrialUpdates.entryF (tilePortT T st))
          (tInv T *ᵥ b) (bitPortOf T (xf i) (hx i)) +
        T.t ^ (1 / 2 : ℝ) * TrialUpdates.localEnergyB (TrialUpdates.entryF (tilePortT T st))
          (ballPorts T (xf i)) (tInv T *ᵥ b))) :
    ∑ i, V i ≤ cVarC P C_pre C_8 C_cross C_B C_casc * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
  classical
  have ht_pos := T.t_pos
  have hC_pos : 0 < C_pre := lt_of_lt_of_le one_pos hpre.hC_ge1
  have hKB := cKB_pos P hC_pos
  have hK := cCascV_nonneg (P := P) (C_8 := C_8) (C_cross := C_cross) (C_casc := C_casc) hC_pos
    (by linarith : 0 < C_B)
  obtain ⟨v, hv⟩ := invT_split (portSite T) (tb_pos T) b
  have hv' : tEnergy T (tInv T *ᵥ b) v ≤ Traces.vecNormSq b := hv
  set f := tInv T *ᵥ b
  have hE := splitEnergy_nonneg (portSite T) (tb_pos T) f v
  set F0 := TrialUpdates.entryF (tilePortT T st)
  set E := tEnergy T f v
  have hinjp : Function.Injective fun i => bitPortOf T (xf i) (hx i) := fun i j h => by
    have h1 := congrArg (portSite T) h
    simp only [portSite_bitPortOf] at h1
    exact hinj h1
  have h1 : ∑ i, TrialUpdates.localEdgeEnergy F0 f (bitPortOf T (xf i) (hx i)) ≤ cKB P C_pre * E := by
    have h2 : ∑ p, TrialUpdates.localEdgeEnergy F0 f p ≤ cKB P C_pre * E := by
      refine le_trans (le_of_eq ?_) (hpre.edge_sum hbr f v)
      unfold TrialUpdates.localEdgeEnergy
      rw [Finset.sum_comm]
    refine le_trans ?_ h2
    rw [← Finset.sum_image (s := Finset.univ) (g := fun i => bitPortOf T (xf i) (hx i))
      (f := fun p => TrialUpdates.localEdgeEnergy F0 f p) fun a _ b _ h => hinjp h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
      edge_nonneg (fun _ _ => sq_nonneg _) f p
  have h2 := sum_ball_energy_le hpre hbr ht1 xf hinj f v
  have hn := pow_le_pow_left₀ (Nat.cast_nonneg _) (ballN_le ht1 hB_le hCB) 4
  have h3 : T.t ^ (1 / 2 : ℝ) * ballN T ^ 4 ≤ C_B ^ 4 * T.t ^ Freedman.sPar := by
    refine (mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg ht_pos.le _)).trans ?_
    rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-3 * Freedman.uPar)) 4, ← Real.rpow_mul ht_pos.le,
      mul_left_comm, ← Real.rpow_add ht_pos]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 ?_) (by positivity)
    unfold Freedman.sPar Freedman.uPar; norm_num
  refine (Finset.sum_le_sum fun i _ => hV i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  set g := T.t ^ Freedman.sPar
  have hg : 0 < g := Real.rpow_pos_of_pos ht_pos _
  have h4 := mul_le_mul_of_nonneg_left h1 hg.le
  have h5 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht_pos.le (1 / 2 : ℝ))
  have h6 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (cKB P C_pre + 288) * E)
  have h7 : g * ∑ i, TrialUpdates.localEdgeEnergy F0 f (bitPortOf T (xf i) (hx i)) +
      T.t ^ (1 / 2 : ℝ) * ∑ i, TrialUpdates.localEnergyB F0 (ballPorts T (xf i)) f ≤
      (cKB P C_pre + (cKB P C_pre + 288) * C_B ^ 4) * g * E := by linarith
  have h8 := mul_le_mul_of_nonneg_left hv'
    (by positivity : 0 ≤ (cKB P C_pre + (cKB P C_pre + 288) * C_B ^ 4) * g)
  refine (mul_le_mul_of_nonneg_left (h7.trans h8) hK).trans_eq ?_
  unfold cVarC; ring

end

end Anderson3D.GapALCasc
