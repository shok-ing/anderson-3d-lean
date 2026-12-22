import Anderson3D.GapALegalRowStep

/-!
# Part A, O3: from single tiles to the whole lattice

`RowSweep` is a sequence of committed tile steps `M 0 → M 1 → … → M n` in any order (one colour, or
all colours one after the other), each with the per-tile data `RowStep`, together with the geometry:
every site lies in at most `M_ov` tested regions, a tile touches nothing within distance `R` of the
complement of its tested region, and the POST-SWEEP terminal set satisfies the collapsed metric
bound. Then at every survivor of the sweep

* `lag_row`, `fourth_row`, `defect_row`, `pair_row`: the final value is at most the entering value
  plus the increases of the tiles whose tested region contains the row (pair), plus a tail
  `K * tau`, `tau = M_ov * Zsum ν * exp(-(ν/2) R)`, with no volume factor.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Telescoping: near steps contribute `δ k`, the others `ε k`. -/
theorem telescope_le (x δ ε : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] (n : ℕ)
    (hnear : ∀ k < n, P k → x (k + 1) ≤ x k + δ k)
    (hfar : ∀ k < n, ¬ P k → x (k + 1) ≤ x k + ε k) :
    x n ≤ x 0 + (∑ k ∈ (Finset.range n).filter P, δ k) +
      ∑ k ∈ (Finset.range n).filter (fun k => ¬ P k), ε k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun k hk => hnear k (by omega)) (fun k hk => hfar k (by omega))
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    by_cases hP : P n
    · have h2 := hnear n (by omega) hP
      rw [ite_eq_left hP, ite_eq_right (not_not.2 hP), Finset.sum_insert (by simp)]
      linarith
    · have h2 := hfar n (by omega) hP
      rw [ite_eq_right hP, ite_eq_left hP, Finset.sum_insert (by simp)]
      linarith

/-- A sweep: committed tile steps with their per-tile data and the geometry of the tiles. -/
structure RowSweep (K : RowConst) (L : ℕ) [NeZero L] where
  n : ℕ
  M : ℕ → MassState L
  S : ℕ → Finset (Torus3D L)
  Q : ℕ → Finset (Torus3D L)
  δU : ℕ → ℝ
  δH : ℕ → ℝ
  δS : ℕ → ℝ
  δW : ℕ → ℝ
  M_ov : ℕ
  R : ℕ
  hL : 4 * (Nat.ceil (2 * K.b) + 2) + 2 < L
  t_eq : (M 0).t = K.t
  coord₀ : CoordOK K (M 0)
  step : ∀ k < n, RowStep K (M k) (M (k + 1)) (S k) (Q k) (δU k) (δH k) (δS k) (δW k)
  overlap : ∀ i, ((Finset.range n).filter fun k => i ∈ Q k).card ≤ M_ov
  sep : ∀ k < n, ∀ i, i ∉ Q k → ∀ a ∈ S k, R ≤ ResetGeom.torusL1Dist L i a
  metric : ∀ x y : Torus3D L, (ResetGeom.torusL1Dist L x y : ℝ) / 2 - K.b ≤
    ResetGeom.collapsedDist L (M n).actᶜ x y

namespace RowSweep

variable {K : RowConst} (Sw : RowSweep K L)

/-- Tiles whose tested region contains `i`. -/
def near (i : Torus3D L) : Finset ℕ := (Finset.range Sw.n).filter fun k => i ∈ Sw.Q k

/-- Tiles whose tested region contains both `i` and `j`. -/
def near2 (i j : Torus3D L) : Finset ℕ :=
  (Finset.range Sw.n).filter fun k => i ∈ Sw.Q k ∧ j ∈ Sw.Q k

/-- Total weight of the far tiles at one row. -/
def tau : ℝ := (Sw.M_ov : ℝ) * (Zsum K.ν * Real.exp (-(K.ν / 2 * (Sw.R : ℝ))))

lemma near_card (i : Torus3D L) : ((Sw.near i).card : ℝ) ≤ Sw.M_ov := by
  exact_mod_cast Sw.overlap i

lemma near2_card (i j : Torus3D L) : ((Sw.near2 i j).card : ℝ) ≤ Sw.M_ov := by
  refine le_trans ?_ (Sw.near_card i)
  exact_mod_cast Finset.card_le_card fun k hk => by
    simp only [near, near2, Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.1⟩

lemma tau_nonneg : 0 ≤ Sw.tau :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg K.Z_pos.le (Real.exp_pos _).le)

/-- Survivors only disappear. -/
lemma act_anti {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ Sw.n) : (Sw.M k).act ⊆ (Sw.M j).act := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (Sw.step k (by omega)).act_sub.trans (ih (by omega))

lemma t_all {k : ℕ} (hk : k ≤ Sw.n) : (Sw.M k).t = K.t := by
  induction k with
  | zero => exact Sw.t_eq
  | succ k ih => rw [(Sw.step k (by omega)).t_eq]; exact ih (by omega)

lemma coord_all {k : ℕ} (hk : k ≤ Sw.n) : CoordOK K (Sw.M k) := by
  induction k with
  | zero => exact Sw.coord₀
  | succ k ih => exact (Sw.step k (by omega)).coordOK (ih (by omega))

lemma term_sub {k : ℕ} (hk : k ≤ Sw.n) : (Sw.M k).actᶜ ⊆ (Sw.M Sw.n).actᶜ :=
  Finset.compl_subset_compl.2 (Sw.act_anti hk le_rfl)

/-- **Invertibility at every prefix**, from the post-sweep metric only. -/
lemma isUnit_all {k : ℕ} (hk : k ≤ Sw.n) : IsUnit (Sw.M k).op.det :=
  (Sw.M k).op_isUnit Sw.hL (fun i hi => lt_of_lt_of_le K.hc (Sw.coord_all hk i hi).2.2)
    (Sw.term_sub hk) Sw.metric

/-- **Exponential decay at every prefix**, from the post-sweep metric only. -/
lemma decay_all {k : ℕ} (hk : k ≤ Sw.n) : (Sw.M k).Decay K.g₀ K.g (2 * K.ν) := by
  have h := (Sw.M k).decay Sw.hL K.hc K.hc12 (fun i hi => (Sw.coord_all hk i hi).2.2)
    (Sw.term_sub hk) Sw.metric
  have hν : 2 * K.ν = K.c / 48 := by unfold RowConst.ν; ring
  rw [hν]; exact h

/-- **Volume-free sum over all far tiles**. -/
theorem sum_far_le (i : Torus3D L) :
    ∑ k ∈ (Finset.range Sw.n).filter (fun k => ¬ i ∈ Sw.Q k), expSum K.ν (Sw.S k) i ≤ Sw.tau := by
  set J := (Finset.range Sw.n).filter (fun k => ¬ i ∈ Sw.Q k) with hJ
  set F := Finset.univ.filter (fun y : Torus3D L => Sw.R ≤ ResetGeom.torusL1Dist L i y) with hF
  have h1 : ∑ k ∈ J, expSum K.ν (Sw.S k) i =
      ∑ k ∈ J, ∑ a ∈ F, if a ∈ Sw.S k then Real.exp (-(K.ν * dR i a)) else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hkn, hkQ⟩ := Finset.mem_filter.1 hk
    rw [← Finset.sum_filter]
    unfold expSum
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ha => ⟨Sw.sep k (Finset.mem_range.1 hkn) i hkQ a ha, ha⟩, fun h => h.2⟩
  rw [h1, Finset.sum_comm]
  have h2 : ∀ a ∈ F, (∑ k ∈ J, if a ∈ Sw.S k then Real.exp (-(K.ν * dR i a)) else 0) ≤
      (Sw.M_ov : ℝ) * Real.exp (-(K.ν * dR i a)) := fun a _ => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine le_trans ?_ (Sw.near_card a)
    exact_mod_cast Finset.card_le_card fun k hk => by
      simp only [hJ, near, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1.1, (Sw.step k (Finset.mem_range.1 hk.1.1)).S_sub hk.2⟩
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (ResetGeom.tail_sum_exp_neg_torusL1Dist_le i K.ν_pos Sw.R)
    (Nat.cast_nonneg _)

private lemma row_of_steps (Sw : RowSweep K L) (f : ℕ → ℝ) (δ : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (i : Torus3D L) (hnear : ∀ k < Sw.n, i ∈ Sw.Q k → f (k + 1) ≤ f k + δ k)
    (hfar : ∀ k < Sw.n, i ∉ Sw.Q k → f (k + 1) ≤ f k + C * expSum K.ν (Sw.S k) i) :
    f Sw.n ≤ f 0 + (∑ k ∈ Sw.near i, δ k) + C * Sw.tau := by
  have h := telescope_le f δ (fun k => C * expSum K.ν (Sw.S k) i) (fun k => i ∈ Sw.Q k) Sw.n
    hnear hfar
  rw [← Finset.mul_sum] at h
  have := mul_le_mul_of_nonneg_left (Sw.sum_far_le i) hC
  unfold near; linarith

/-- **Lag at the end of the sweep.** -/
theorem lag_row {i : Torus3D L} (hi : i ∈ (Sw.M Sw.n).act) :
    ‖(Sw.M Sw.n).U i‖ ≤ ‖(Sw.M 0).U i‖ + (∑ k ∈ Sw.near i, Sw.δU k) + K.KU * Sw.tau :=
  row_of_steps Sw (fun k => ‖(Sw.M k).U i‖) Sw.δU K.KU_nonneg i
    (fun k hk hQ => (Sw.step k hk).lag i hQ (Sw.act_anti (by omega) le_rfl hi))
    (fun k hk hQ => (Sw.step k hk).lag_remote (Sw.isUnit_all (by omega)) (Sw.isUnit_all (by omega))
      (Sw.decay_all (by omega)) (Sw.coord_all (by omega)) (Sw.act_anti (by omega) le_rfl hi)
      fun h => hQ ((Sw.step k hk).S_sub h))

/-- **Fourth sum at the end of the sweep** (at the entering clock). -/
theorem fourth_row {i : Torus3D L} (hi : i ∈ (Sw.M Sw.n).act) :
    (Sw.M Sw.n).H4 i ≤ (Sw.M 0).H4 i + (∑ k ∈ Sw.near i, Sw.δH k) + K.KH * Sw.tau :=
  row_of_steps Sw (fun k => (Sw.M k).H4 i) Sw.δH K.KH_nonneg i
    (fun k hk hQ => (Sw.step k hk).fourth i hQ (Sw.act_anti (by omega) le_rfl hi))
    (fun k hk hQ => (Sw.step k hk).fourth_remote (Sw.t_all (by omega)) (Sw.isUnit_all (by omega))
      (Sw.isUnit_all (by omega)) (Sw.decay_all (by omega)) (Sw.decay_all (by omega))
      (Sw.coord_all (by omega)) (Sw.act_anti (by omega) le_rfl hi)
      fun h => hQ ((Sw.step k hk).S_sub h))

/-- **Weighted defect at the end of the sweep** (at the entering clock). -/
theorem defect_row {i : Torus3D L} (hi : i ∈ (Sw.M Sw.n).act) :
    (Sw.M Sw.n).S2 i ≤ (Sw.M 0).S2 i + (∑ k ∈ Sw.near i, Sw.δS k) + K.KS * Sw.tau :=
  row_of_steps Sw (fun k => (Sw.M k).S2 i) Sw.δS K.KS_nonneg i
    (fun k hk hQ => (Sw.step k hk).defect i hQ (Sw.act_anti (by omega) le_rfl hi))
    (fun k hk hQ => (Sw.step k hk).defect_remote (Sw.t_all (by omega)) (Sw.isUnit_all (by omega))
      (Sw.isUnit_all (by omega)) (Sw.decay_all (by omega)) (Sw.decay_all (by omega))
      (Sw.coord_all (by omega)) (Sw.coord_all (by omega)) (Sw.act_anti (by omega) le_rfl hi)
      fun h => hQ ((Sw.step k hk).S_sub h))

/-- **Weighted pair at the end of the sweep.** -/
theorem pair_row {i j : Torus3D L} (hi : i ∈ (Sw.M Sw.n).act) (hj : j ∈ (Sw.M Sw.n).act)
    (hij : i ≠ j) :
    wt i j * (Sw.M Sw.n).W i j ≤ wt i j * (Sw.M 0).W i j + (∑ k ∈ Sw.near2 i j, Sw.δW k) +
      2 * K.KW * Sw.tau := by
  have hL3 : 3 ≤ L := by have := Sw.hL; omega
  have hwc : wt i j = wt j i := by
    unfold wt; rw [show ResetGeom.torusLinfDist L i j = ResetGeom.torusLinfDist L j i by
      unfold ResetGeom.torusLinfDist
      rw [ResetGeom.zmodDist_comm (i 0), ResetGeom.zmodDist_comm (i 1),
        ResetGeom.zmodDist_comm (i 2)]]
  let e : Torus3D L → ℕ → ℝ := fun x k => if x ∈ Sw.Q k then 0 else expSum K.ν (Sw.S k) x
  have he : ∀ x k, 0 ≤ e x k := fun x k => by
    dsimp only [e]; split_ifs
    · exact le_rfl
    · exact expSum_nonneg _ _ _
  have hesum : ∀ (x : Torus3D L) (J : Finset ℕ), J ⊆ Finset.range Sw.n →
      ∑ k ∈ J, e x k ≤ Sw.tau := fun x J hJ => by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hJ fun k _ _ => he x k) ?_
    refine le_trans (le_of_eq ?_) (Sw.sum_far_le x)
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by dsimp only [e]; split_ifs <;> rfl
  have h := telescope_le (fun k => wt i j * (Sw.M k).W i j) Sw.δW
    (fun k => K.KW * (e i k + e j k)) (fun k => i ∈ Sw.Q k ∧ j ∈ Sw.Q k) Sw.n
    (fun k hk hQ => (Sw.step k hk).pair i hQ.1 j hQ.2 (Sw.act_anti (by omega) le_rfl hi)
      (Sw.act_anti (by omega) le_rfl hj) hij)
    (fun k hk hQ => by
      have hrem := fun (x y : Torus3D L) (hx : x ∈ (Sw.M Sw.n).act) (hy : y ∈ (Sw.M Sw.n).act)
          (hxQ : x ∉ Sw.Q k) =>
        (Sw.step k hk).pair_remote (Sw.isUnit_all (by omega)) (Sw.isUnit_all (by omega))
          (Sw.decay_all (by omega)) (Sw.coord_all (by omega)) (Sw.coord_all (by omega))
          (Sw.act_anti (by omega) le_rfl hx) (fun h => hxQ ((Sw.step k hk).S_sub h))
          (Sw.act_anti (by omega) le_rfl hy)
      have hKW := K.KW_nonneg
      by_cases hiQ : i ∈ Sw.Q k
      · have hjQ : j ∉ Sw.Q k := fun hc => hQ ⟨hiQ, hc⟩
        have h1 := hrem j i hj hi hjQ
        have h2 : e j k = expSum K.ν (Sw.S k) j := by dsimp only [e]; rw [ite_eq_right hjQ]
        have h3 := mul_nonneg hKW (he i k)
        rw [hwc, (Sw.M (k + 1)).W_symm hL3 i j, (Sw.M k).W_symm hL3 i j, h2]
        linarith
      · have h1 := hrem i j hi hj hiQ
        have h2 : e i k = expSum K.ν (Sw.S k) i := by dsimp only [e]; rw [ite_eq_right hiQ]
        have h3 := mul_nonneg hKW (he j k)
        rw [h2]
        linarith)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  have h1 := hesum i _ (Finset.filter_subset (fun k => ¬ (i ∈ Sw.Q k ∧ j ∈ Sw.Q k)) _)
  have h2 := hesum j _ (Finset.filter_subset (fun k => ¬ (i ∈ Sw.Q k ∧ j ∈ Sw.Q k)) _)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) K.KW_nonneg
  unfold near2
  linarith

end RowSweep

end

end Anderson3D.GapALegal
