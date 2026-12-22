import Anderson3D.BdryStepBox

/-!
# Step approximants of Green entries, part 2: the finished run

For every `R : Rows k`, every horizon, sample, stage `s < m` and every two sites `x, y`:

* `greenCuts` : a finite set of cuts, made of the stored records near `x` and at `y` and of the level cuts of the stored box inverse.
* `greenCuts_card` : at most `exp (cellC k (1 + log (1 / (σ² q^(s+1))))^3)` cuts, uniformly in the horizon and the volume.
* `stEnt_two` : the masked entry of stage `s` changes by at most `boxC * clock s` inside a cell.
* **`stEnt_step`** : so it is a step function on these cells up to `boxC * clock s`.
* **`finEnt_step`** : with the freezing theorem, the same for the masked entry of the endpoint, off the masks of the two sites, up to `C ρ^s`.
* `cellC_pow` : for fixed `σ` the number of cells is at most `exp (C (1 + s)^3)`.

There is no condition on the distance of `x` and `y`, and none on the size of the clock.
-/

namespace Anderson3D.Bdry

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.ResetGeom
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.Buf0 Anderson3D.GapC
open Anderson3D.Multiscale.MasterRepair (coreOfRun)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.GapCRow
open Anderson3D.GapLoc (sameCell_sub sameCell_symm' sameCell_trans')
open AndersonTools

noncomputable section

/-! ## One energy in each cell -/

/-- An energy above all cuts. -/
def topE (S : Finset ℝ) : ℝ := if h : S.Nonempty then S.max' h + 1 else 0

/-- The energies which represent the cells. -/
def repSet (S : Finset ℝ) : Finset ℝ := insert (topE S) S

lemma repSet_card (S : Finset ℝ) : (repSet S).card ≤ S.card + 1 := Finset.card_insert_le _ _

lemma exists_rep (S : Finset ℝ) (E : ℝ) : ∃ e ∈ repSet S, Replay.sameCell S E e := by
  by_cases h : (S.filter fun p => E ≤ p).Nonempty
  · have h1 := Finset.mem_filter.1 ((S.filter fun p => E ≤ p).min'_mem h)
    refine ⟨_, Finset.mem_insert_of_mem h1.1, fun p hp => ⟨fun hpE => lt_of_lt_of_le hpE h1.2, fun hpe => ?_⟩⟩
    by_contra hn
    exact absurd ((S.filter fun p => E ≤ p).min'_le p (Finset.mem_filter.2 ⟨hp, not_lt.1 hn⟩)) (not_le.2 hpe)
  · refine ⟨_, Finset.mem_insert_self _ _, fun p hp => ⟨fun _ => ?_, fun _ => ?_⟩⟩
    · have h1 : S.Nonempty := ⟨p, hp⟩
      unfold topE
      rw [dite_eq_left h1]
      linarith [S.le_max' p hp]
    · by_contra hn
      exact h ⟨p, Finset.mem_filter.2 ⟨hp, not_lt.1 hn⟩⟩

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb} (R : Rows k)

/-! ## The cuts -/

/-- The ball around `x` whose records are read at stage `s`. -/
abbrev gBall (z : Hz k) (s : ℕ) (x : Torus3D z.H.L) : Finset (Torus3D z.H.L) :=
  ballF x (2 * z.H.clock s ^ (-4 : ℝ))

/-- Number of levels. -/
def gK (z : Hz k) (s : ℕ) : ℕ := Nat.ceil (6 / cDamp z.P (z.H.clock s) / z.H.clock s ^ 50)

/-- Cuts of the records in the ball and at `y`. -/
def nearCuts (z : Hz k) (ω : z.Om) (s : ℕ) (x y : Torus3D z.H.L) : Finset ℝ :=
  (insert y (gBall z s x)).biUnion (siteCuts z (R.T z) ω s)

/-- **Cuts for the entry `x, y` of stage `s`.** -/
def greenCuts (z : Hz k) (ω : z.Om) (s : ℕ) (x y : Torus3D z.H.L) : Finset ℝ :=
  nearCuts R z ω s x y ∪ (repSet (nearCuts R z ω s x y)).biUnion fun e =>
    recCuts z.H.κ (gBall z s x) (z.H.clock s) (stRec z (R.T z) ω s e) (gK z s) (z.H.clock s ^ 50)

/-! ## Two energies in one cell -/

/-- Constant of the approximation. -/
def boxC : ℝ := 2 + (79101 : ℝ) ^ 3 * 2

/-- The stored records of the run at one energy off the cuts, near `x`, are those of the representative. -/
lemma fin_rec (z : Hz k) (ω : z.Om) {s : ℕ} (hs : s ≤ z.H.m) {E e : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω s hs).cuts : Set ℝ)) {x y : Torus3D z.H.L}
    (h : Replay.sameCell (nearCuts R z ω s x y) E e) {v : Torus3D z.H.L} (hv : v ∈ insert y (gBall z s x)) :
    ((finSt R z ω s hs E).site v).kind = (stRec z (R.T z) ω s e v).kind ∧
      ((finSt R z ω s hs E).site v).a = (stRec z (R.T z) ω s e v).a ∧
      ((finSt R z ω s hs E).site v).rStored = (stRec z (R.T z) ω s e v).rStored := by
  have h1 := stRec_eq (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z)
    (R.hDag z).mid ω s hs hE hc v
  have h2 := stRec_const (R.hLocal z) ω s v (sameCell_sub (Finset.subset_biUnion_of_mem _ hv) h)
  rw [h2] at h1
  exact h1

/-- **The masked entry of stage `s` in one cell of `greenCuts`.** -/
theorem stEnt_two (z : Hz k) (ω : z.Om) {s : ℕ} (hs : s ≤ z.H.m) (x y : Torus3D z.H.L) {E E' : ℝ}
    (hE : E ∈ Ioo z.P.u z.P.v) (hE' : E' ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω s hs).cuts : Set ℝ))
    (hc' : E' ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω s hs).cuts : Set ℝ))
    (h1 : E ∉ greenCuts R z ω s x y) (h1' : E' ∉ greenCuts R z ω s x y)
    (h : Replay.sameCell (greenCuts R z ω s x y) E E') :
    ‖stEnt R z ω s hs E x y - stEnt R z ω s hs E' x y‖ ≤ boxC * z.H.clock s := by
  have ht := z.H.clock_pos s
  have ht1 := z.H.clock_le_one s
  have hC : 0 ≤ boxC * z.H.clock s := mul_nonneg (by unfold boxC; positivity) ht.le
  obtain ⟨e, he, hee⟩ := exists_rep (nearCuts R z ω s x y) E
  have hN : Replay.sameCell (nearCuts R z ω s x y) E E' := sameCell_sub Finset.subset_union_left h
  have hee' : Replay.sameCell (nearCuts R z ω s x y) E' e := sameCell_trans' (sameCell_symm' hN) hee
  have k1 := fun v hv => fin_rec R z ω hs hE hc hee (v := v) hv
  have k2 := fun v hv => fin_rec R z ω hs hE' hc' hee' (v := v) hv
  have hx0 : dR x x = 0 := by unfold dR; rw [torusL1Dist_self]; norm_num
  have hx : x ∈ insert y (gBall z s x) := Finset.mem_insert_of_mem (mem_ballF.2 (by rw [hx0]; positivity))
  have hy : y ∈ insert y (gBall z s x) := Finset.mem_insert_self _ _
  have c1 := fun v hv => stRec_const (R.hLocal z) ω s v (sameCell_sub (Finset.subset_biUnion_of_mem _ hv) hee)
  have c2 := fun v hv => stRec_const (R.hLocal z) ω s v (sameCell_sub (Finset.subset_biUnion_of_mem _ hv) hee')
  unfold stEnt
  rw [c1 x hx, c1 y hy, c2 x hx, c2 y hy]
  by_cases hk : (stRec z (R.T z) ω s e x).kind = .coupled ∧ (stRec z (R.T z) ω s e y).kind = .coupled
  swap
  · rw [ite_eq_right hk, ite_eq_right hk, sub_zero, norm_zero]; exact hC
  rw [ite_eq_left hk, ite_eq_left hk]
  obtain ⟨l1, l2⟩ := (repairedRun z.P z.H z.S0 (R.inp z) ω s hs).legal E hE hc
  obtain ⟨l1', l2'⟩ := (repairedRun z.P z.H z.S0 (R.inp z) ω s hs).legal E' hE' hc'
  have eE := (repairedRun z.P z.H z.S0 (R.inp z) ω s hs).evalE E hE hc
  have eE' := (repairedRun z.P z.H z.S0 (R.inp z) ω s hs).evalE E' hE' hc'
  have act : ∀ (st : GlobalStageState z.H.L) (v : Torus3D z.H.L), (st.site v).kind = .coupled → v ∈ st.activeSet :=
    fun st v hv => by simp [GlobalStageState.activeSet, hv]
  have hsub : recCuts z.H.κ (gBall z s x) (z.H.clock s) (stRec z (R.T z) ω s e) (gK z s) (z.H.clock s ^ 50) ⊆
      greenCuts R z ω s x y :=
    (Finset.subset_biUnion_of_mem (fun e => recCuts z.H.κ (gBall z s x) (z.H.clock s) (stRec z (R.T z) ω s e) (gK z s)
      (z.H.clock s ^ 50)) he).trans Finset.subset_union_right
  have hcr := z.P.hcr_pos
  have hδ : 0 < z.H.clock s ^ 50 := by positivity
  have key := legal_two (i := x) (j := y) l2 l2' (z.coreNum.small s) ht (l2.t_eq.trans (by rw [l1]))
    (l2'.t_eq.trans (by rw [l1'])) (lattice_size hs (z.coreNum.entry s)) (rec := stRec z (R.T z) ω s e)
    (fun v hv => k1 v (Finset.mem_insert_of_mem hv)) (fun v hv => k2 v (Finset.mem_insert_of_mem hv)) (K := gK z s)
    hδ (by rw [← div_le_iff₀ hδ]; exact Nat.le_ceil _)
    (by rw [eE, eE']; exact sameCell_sub hsub h) (by rw [eE]; exact fun h' => h1 (hsub h'))
    (by rw [eE']; exact fun h' => h1' (hsub h')) (act _ _ ((k1 x hx).1.trans hk.1)) (act _ _ ((k1 y hy).1.trans hk.2))
    (act _ _ ((k2 x hx).1.trans hk.1)) (act _ _ ((k2 y hy).1.trans hk.2))
  refine key.trans ?_
  set t := z.H.clock s with htd
  have hcard := ballF_card x ht ht1
  set n : ℝ := ((ballF x (2 * t ^ (-4 : ℝ))).card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have p1 : t ^ 10 ≤ t := pow_le_of_le_one ht.le ht1 (by norm_num)
  have p2 : t ^ 2 ≤ t := pow_le_of_le_one ht.le ht1 (by norm_num)
  have p3 : n ^ 3 ≤ (79101 / t ^ 16) ^ 3 := pow_le_pow_left₀ hn0 hcard 3
  have p4 : n ^ 2 * (Real.sqrt 2 * n * t ^ 50) ≤ (79101 : ℝ) ^ 3 * 2 * t := by
    calc n ^ 2 * (Real.sqrt 2 * n * t ^ 50) = n ^ 3 * Real.sqrt 2 * t ^ 50 := by ring
      _ ≤ (79101 / t ^ 16) ^ 3 * 2 * t ^ 50 := by gcongr
      _ = (79101 : ℝ) ^ 3 * 2 * t ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left p2 (by norm_num)
  unfold boxC
  linarith

/-! ## The number of cuts -/

/-- Constant of `cellMax`. -/
def recC (k : Consts3 ha hab hb) : ℝ :=
  (1 + 1 / |Real.log k.q|) * ((k.KS.C_heat_cut + 37) + (((4096 : ℕ) : ℝ) + 2) * (k.KS.C_ord_cut + 37))

lemma recC_nonneg (k : Consts3 ha hab hb) : 0 ≤ recC k := by
  have h1 := k.KS.hCord_nn
  have h2 := k.KS.hCheat_nn
  unfold recC; positivity

/-- Constant of the levels. -/
def levC (k : Consts3 ha hab hb) : ℝ := 4 * 8 * (79101 : ℝ) ^ 3 * (24 / (refP k).c_r + 3) + 1

/-- **Constant of the number of cells.** -/
def cellC (k : Consts3 ha hab hb) : ℝ := Real.log (79103 * levC k) + 115 + recC k

lemma levC_ge (k : Consts3 ha hab hb) : 1 ≤ levC k := by
  have := (refP k).hcr_pos
  unfold levC
  have : 0 ≤ 4 * 8 * (79101 : ℝ) ^ 3 * (24 / (refP k).c_r + 3) := by positivity
  linarith

lemma cellC_nonneg (k : Consts3 ha hab hb) : 0 ≤ cellC k := by
  have h1 := Real.log_nonneg (show 1 ≤ 79103 * levC k by linarith [levC_ge k])
  have h2 := recC_nonneg k
  unfold cellC; linarith

/-- **The number of cuts for one entry**, uniform in the horizon and the volume. -/
theorem greenCuts_card (z : Hz k) (ω : z.Om) {s : ℕ} (hs : s < z.H.m) (x y : Torus3D z.H.L) :
    ((greenCuts R z ω s x y).card : ℝ) ≤
      Real.exp (cellC k * (1 + Real.log (1 / (z.σ ^ 2 * k.q ^ (s + 1)))) ^ 3) := by
  have hq : 0 < k.q := by linarith [k.hq_lo]
  have hσ := z.hσ0
  have ht := z.H.clock_pos s
  have ht1 := z.H.clock_le_one s
  set t := z.H.clock s with htd
  set w := z.σ ^ 2 * k.q ^ (s + 1) with hw
  have hw0 : 0 < w := by positivity
  have hwt : w ≤ t := by
    have h1 := mul_le_mul_of_nonneg_right (sigma_sq_le_lambdaSq z) (pow_pos hq s).le
    refine le_trans ?_ h1
    rw [hw, pow_succ]
    have : z.σ ^ 2 * (k.q ^ s * k.q) ≤ z.σ ^ 2 * (k.q ^ s * 1) := by
      gcongr; exact k.hq_lt1.le
    rwa [mul_one] at this
  set l := Real.log (1 / w) with hl
  have hl0 : 0 ≤ l := Real.log_nonneg (by rw [le_div_iff₀ hw0]; linarith)
  have hexp : ∀ n : ℕ, 1 / t ^ n ≤ Real.exp (n * l) := fun n => by
    rw [Real.exp_nat_mul, hl, Real.exp_log (by positivity), div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hw0.le hwt n)
  have hone : ∀ n : ℕ, 1 ≤ Real.exp (n * l) := fun n => Real.one_le_exp (by positivity)
  -- the ball
  have hB := ballF_card x ht ht1
  set nB := (gBall z s x).card with hnB
  have hB' : (nB : ℝ) ≤ 79101 * Real.exp (16 * l) := by
    refine hB.trans ?_
    have := hexp 16
    push_cast at this
    calc 79101 / t ^ 16 = 79101 * (1 / t ^ 16) := by ring
      _ ≤ _ := by gcongr
  -- the records
  set M := cellMax k z.σ s with hM
  have hM1 : 1 ≤ M := by
    rw [hM]; unfold cellMax
    refine Real.one_le_exp (mul_nonneg (recC_nonneg k) (pow_nonneg ?_ 3))
    change 0 ≤ 1 + l
    linarith
  have hMe : M = Real.exp (recC k * (1 + l) ^ 3) := rfl
  have hN : ((nearCuts R z ω s x y).card : ℝ) + 1 ≤ 79103 * Real.exp (16 * l) * M := by
    have h1 : ((nearCuts R z ω s x y).card : ℝ) ≤ ((nB : ℝ) + 1) * M := by
      have h2 : ((nearCuts R z ω s x y).card : ℝ) ≤ ∑ v ∈ insert y (gBall z s x), ((siteCuts z (R.T z) ω s v).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      refine h2.trans ((Finset.sum_le_card_nsmul _ _ M fun v _ => R.siteCuts_card_le z ω ⟨s, hs⟩ v).trans ?_)
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      exact_mod_cast Finset.card_insert_le _ _
    have h3 := hone 16
    push_cast at h3
    nlinarith [mul_le_mul_of_nonneg_right hB' (show 0 ≤ M by linarith),
      mul_le_mul h3 hM1 zero_le_one (Real.exp_pos _).le]
  -- the levels
  have hcr : 0 < (refP k).c_r := (refP k).hcr_pos
  have hKg : (2 * (gK z s : ℝ) + 1) ≤ (24 / (refP k).c_r + 3) * Real.exp (51 * l) := by
    have h1 : (gK z s : ℝ) ≤ 6 / cDamp z.P t / t ^ 50 + 1 :=
      (Nat.ceil_lt_add_one (by unfold cDamp; have := z.P.hcr_pos; positivity)).le
    have h2 : 6 / cDamp z.P t / t ^ 50 = 12 / (refP k).c_r * (1 / t ^ 51) := by
      have e : z.P.c_r = (refP k).c_r := rfl
      unfold cDamp
      rw [e]
      field_simp
      norm_num
    have h3 := hexp 51
    have h4 := hone 51
    push_cast at h3 h4
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 12 / (refP k).c_r by positivity)
    have e6 : (24 / (refP k).c_r + 3) * Real.exp (51 * l) =
        2 * (12 / (refP k).c_r * Real.exp (51 * l)) + 3 * Real.exp (51 * l) := by ring
    rw [e6]
    rw [h2] at h1
    linarith
  have hL : ∀ e, ((recCuts z.H.κ (gBall z s x) t (stRec z (R.T z) ω s e) (gK z s) (t ^ 50)).card : ℝ) + 1 ≤
      levC k * Real.exp (99 * l) := fun e => by
    have h1 : ((recCuts z.H.κ (gBall z s x) t (stRec z (R.T z) ω s e) (gK z s) (t ^ 50)).card : ℝ) ≤
        4 * 8 * (nB : ℝ) ^ 3 * (2 * (gK z s : ℝ) + 1) := by
      exact_mod_cast recCuts_card z.H.κ (gBall z s x) t (stRec z (R.T z) ω s e) (gK z s) (show 0 < t ^ 50 by positivity)
    have h2 : 4 * 8 * (nB : ℝ) ^ 3 * (2 * (gK z s : ℝ) + 1) ≤
        4 * 8 * (79101 * Real.exp (16 * l)) ^ 3 * ((24 / (refP k).c_r + 3) * Real.exp (51 * l)) := by gcongr
    have h3 : 4 * 8 * (79101 * Real.exp (16 * l)) ^ 3 * ((24 / (refP k).c_r + 3) * Real.exp (51 * l)) =
        4 * 8 * (79101 : ℝ) ^ 3 * (24 / (refP k).c_r + 3) * Real.exp (99 * l) := by
      have h4 : Real.exp (99 * l) = Real.exp (16 * l) ^ 3 * Real.exp (51 * l) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      rw [h4]; ring
    have h5 := hone 99
    push_cast at h5
    have e6 : levC k * Real.exp (99 * l) =
        4 * 8 * (79101 : ℝ) ^ 3 * (24 / (refP k).c_r + 3) * Real.exp (99 * l) + Real.exp (99 * l) := by
      unfold levC; ring
    rw [e6]
    linarith
  -- together
  have hlev := levC_ge k
  have hA0 : 0 ≤ levC k * Real.exp (99 * l) := by positivity
  have hT : ((greenCuts R z ω s x y).card : ℝ) ≤ (79103 * Real.exp (16 * l) * M) * (levC k * Real.exp (99 * l)) := by
    set N : ℝ := ((nearCuts R z ω s x y).card : ℝ) with hNd
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    have g1 : ((greenCuts R z ω s x y).card : ℝ) ≤ N + ∑ e ∈ repSet (nearCuts R z ω s x y),
        ((recCuts z.H.κ (gBall z s x) t (stRec z (R.T z) ω s e) (gK z s) (t ^ 50)).card : ℝ) := by
      have := (Finset.card_union_le (nearCuts R z ω s x y) ((repSet (nearCuts R z ω s x y)).biUnion fun e =>
        recCuts z.H.κ (gBall z s x) t (stRec z (R.T z) ω s e) (gK z s) (t ^ 50))).trans
          (Nat.add_le_add_left Finset.card_biUnion_le _)
      rw [hNd]
      unfold greenCuts
      exact_mod_cast this
    have g2 : ∑ e ∈ repSet (nearCuts R z ω s x y),
        ((recCuts z.H.κ (gBall z s x) t (stRec z (R.T z) ω s e) (gK z s) (t ^ 50)).card : ℝ) ≤
        (N + 1) * (levC k * Real.exp (99 * l) - 1) := by
      refine (Finset.sum_le_card_nsmul _ _ (levC k * Real.exp (99 * l) - 1) fun e _ => by linarith [hL e]).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (by rw [hNd]; exact_mod_cast repSet_card (nearCuts R z ω s x y)) ?_
      have h5 := hone 99
      push_cast at h5
      nlinarith
    have g3 := mul_le_mul_of_nonneg_right hN hA0
    nlinarith
  refine hT.trans (le_of_eq_of_le (b := Real.exp (Real.log (79103 * levC k) + 115 * l + recC k * (1 + l) ^ 3)) ?_
    (Real.exp_le_exp.2 ?_))
  · rw [hMe, Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
      show (115 : ℝ) * l = 16 * l + 99 * l by ring, Real.exp_add]
    ring
  · have h1 : 1 + l ≤ (1 + l) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 := Real.log_nonneg (show 1 ≤ 79103 * levC k by linarith)
    unfold cellC
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ (1 + l) ^ 3 by linarith) h2]

/-- For fixed disorder the exponent is cubic in the stage. -/
lemma cellC_pow (σ : ℝ) (hσ : 0 < σ) (s : ℕ) (h : σ ^ 2 * k.q ^ (s + 1) ≤ 1) :
    cellC k * (1 + Real.log (1 / (σ ^ 2 * k.q ^ (s + 1)))) ^ 3 ≤
      cellC k * (1 + |Real.log (σ ^ 2)| + |Real.log k.q|) ^ 3 * (1 + (s : ℝ)) ^ 3 := by
  have hq : 0 < k.q := by linarith [k.hq_lo]
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 3) (cellC_nonneg k)
  · have := Real.log_nonneg (show 1 ≤ 1 / (σ ^ 2 * k.q ^ (s + 1)) by rwa [le_div_iff₀ (by positivity), one_mul])
    linarith
  · rw [one_div, Real.log_inv, Real.log_mul (by positivity) (by positivity), Real.log_pow k.q]
    have h1 := neg_abs_le (Real.log (σ ^ 2))
    have h2 := neg_abs_le (Real.log k.q)
    have h3 := abs_nonneg (Real.log (σ ^ 2))
    have h4 := abs_nonneg (Real.log k.q)
    have h5 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    push_cast
    nlinarith [mul_nonneg h5 h3, mul_nonneg h5 h4, mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ s + 1 by linarith)]

/-! ## Step functions -/

open Classical in
/-- A function which is almost constant on cells is almost a step function. -/
lemma exists_step {F : ℝ → ℂ} {G : Set ℝ} {S : Finset ℝ} {c : ℝ}
    (h : ∀ E ∈ G, ∀ E' ∈ G, Replay.sameCell S E E' → ‖F E - F E'‖ ≤ c) :
    ∃ g : ℝ → ℂ, (∀ E E', Replay.sameCell S E E' → g E = g E') ∧ ∀ E ∈ G, ‖F E - g E‖ ≤ c := by
  refine ⟨fun E => F (Classical.epsilon fun e => e ∈ G ∧ Replay.sameCell S E e), fun E E' hs => ?_, fun E hE => ?_⟩
  · have : (fun e => e ∈ G ∧ Replay.sameCell S E e) = fun e => e ∈ G ∧ Replay.sameCell S E' e := by
      funext e
      exact propext (and_congr_right fun _ => ⟨fun h1 => sameCell_trans' (sameCell_symm' hs) h1,
        fun h1 => sameCell_trans' hs h1⟩)
    dsimp only
    rw [this]
  · obtain ⟨h1, h2⟩ := Classical.epsilon_spec (p := fun e => e ∈ G ∧ Replay.sameCell S E e)
      ⟨E, hE, fun _ _ => Iff.rfl⟩
    exact h E hE _ h1 h2

/-- **The masked entry of stage `s` is a step function up to `boxC * clock s`.** -/
theorem stEnt_step (z : Hz k) (ω : z.Om) {s : ℕ} (hs : s < z.H.m) (x y : Torus3D z.H.L) :
    ∃ (S : Finset ℝ) (g : ℝ → ℂ),
      (S.card : ℝ) ≤ Real.exp (cellC k * (1 + Real.log (1 / (z.σ ^ 2 * k.q ^ (s + 1)))) ^ 3) ∧
      (∀ E E', Replay.sameCell S E E' → g E = g E') ∧
      ∀ E ∈ Ioo z.P.u z.P.v, E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω s hs.le).cuts : Set ℝ) → E ∉ S →
        ‖stEnt R z ω s hs.le E x y - g E‖ ≤ boxC * z.H.clock s := by
  obtain ⟨g, h1, h2⟩ := exists_step (F := fun E => stEnt R z ω s hs.le E x y) (S := greenCuts R z ω s x y)
    (G := {E | E ∈ Ioo z.P.u z.P.v ∧ E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω s hs.le).cuts : Set ℝ) ∧
      E ∉ greenCuts R z ω s x y}) (c := boxC * z.H.clock s)
    fun E hE E' hE' h => stEnt_two R z ω hs.le x y hE.1 hE'.1 hE.2.1 hE'.2.1 hE.2.2 hE'.2.2 h
  exact ⟨_, g, greenCuts_card R z ω hs x y, h1, fun E a b c => h2 E ⟨a, b, c⟩⟩

/-- Constant of the approximation of the endpoint. -/
def endC (k : Consts3 ha hab hb) : ℝ := greenK k / (1 - sumRho k) + boxC

/-- **The masked entry of the endpoint is a step function up to `endC ρ^s`**, for every late stage `s` with later
clocks below the thresholds of the path length `l`, if both sites are outside the masks of `l`. The event does not
depend on `s`. -/
theorem finEnt_step (z : Hz k) (hSw : SweepGreenRow z (R.T z)) (hp : PrecSmall z.P z.H)
    {co cc C_V C_Y c_Y ζ θ : ℝ} (hM : MaskBounds (R.inp z) (R.geo z) co cc C_V C_Y c_Y ζ θ) (ω : z.Om) {s l : ℕ}
    (hs : s < z.H.m) (hl : Late z s)
    (hth : ∀ i, s < i → i ≤ z.H.m → z.H.clock i ≤ thOrd co l ∧ z.H.clock i ≤ thClr cc l) {x y : Torus3D z.H.L}
    (hx : x ∉ maskV z.P z.H (coreOfRun _ (R.geo z)) co cc l (fullOmegaFlips ω) ∪
      maskY z.P z.H (coreOfRun _ (R.geo z)) co cc l ω)
    (hy : y ∉ maskV z.P z.H (coreOfRun _ (R.geo z)) co cc l (fullOmegaFlips ω) ∪
      maskY z.P z.H (coreOfRun _ (R.geo z)) co cc l ω) :
    ∃ (S : Finset ℝ) (g : ℝ → ℂ),
      (S.card : ℝ) ≤ Real.exp (cellC k * (1 + Real.log (1 / (z.σ ^ 2 * k.q ^ (s + 1)))) ^ 3) ∧
      (∀ E E', Replay.sameCell S E E' → g E = g E') ∧
      ∀ E ∈ Ioo z.P.u z.P.v, E ∉ (repairedFinalCuts z.P z.H z.S0 (R.inp z) ω : Set ℝ) → E ∉ S →
        ‖finEnt R z ω E x y - g E‖ ≤ endC k * sumRho k ^ s := by
  obtain ⟨S, g, h1, h2, h3⟩ := stEnt_step R z ω hs x y
  refine ⟨S, g, h1, h2, fun E hE hc hES => ?_⟩
  have a1 := pair_freezing R z hSw hp hM ω hE hc hs.le hl hth hx hy
  have a2 := h3 E hE (fun h => hc (run_cuts_mono (S0 := z.S0) (I := R.inp z) ω s hs.le z.H.m hs.le le_rfl h)) hES
  have a3 : z.H.clock s ≤ sumRho k ^ s := by
    refine le_trans ?_ (clock_rpow_le z s)
    have h4 := Real.rpow_le_rpow_of_exponent_ge (z.H.clock_pos s) (z.H.clock_le_one s)
      (show exp3 / 2 ≤ 1 by linarith [exp3_le_one, exp3_pos])
    rwa [Real.rpow_one] at h4
  have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ boxC by unfold boxC; positivity)
  unfold endC
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a1 (a2.trans a4))

end

end Anderson3D.Bdry
