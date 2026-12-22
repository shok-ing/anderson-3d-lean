import Anderson3D.MsdLocWhole

/-!
# One sweep of a stage: the colours

Moment proof, step 12 and the sweep of step 14.

* `colour_obs`: one colour. The tiles between the first positions of two successive colours have disjoint boxes.
* **`sweep_obs`**: the whole sweep.
-/

namespace Anderson3D.Msd

open Finset Filter
open Anderson3D.AugSweep
open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.Multiscale Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapLoc Anderson3D.GapAL Anderson3D.GapAUniform
open Anderson3D.GapALegal
open AndersonTools
open scoped BigOperators Matrix Topology

noncomputable section

set_option linter.unusedSectionVars false

/-- The error of a tile. -/
def errT (N W t : ℝ) : ℝ := N * (W * (2 * Real.exp (-(1 / t))))

lemma chain_le {f : ℕ → ℝ} {e : ℝ} (n : ℕ) (h : ∀ i < n, f (i + 1) ≤ f i + e) : f n ≤ f 0 + n * e := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun i hi => h i (hi.trans (Nat.lt_succ_self n))
    have h2 := h n (Nat.lt_succ_self n)
    push_cast
    linarith

section Clr

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}

/-- The colour at a position. -/
def colAt (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m) (j : ℕ) : ℕ :=
  if h : j < (sched F A_pass signOf s).order.length then (I.color s (sched F A_pass signOf s).order[j]).val else 0

lemma colAt_eq (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m) {j : ℕ}
    (h : j < (sched F A_pass signOf s).order.length) :
    colAt F A_pass signOf s j = (I.color s (sched F A_pass signOf s).order[j]).val := dite_eq_left h

lemma colAt_mono (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m) (i j : ℕ)
    (hij : i ≤ j) (hj : j < (sched F A_pass signOf s).order.length) : colAt F A_pass signOf s i ≤ colAt F A_pass signOf s j := by
  rw [colAt_eq F A_pass signOf s (hij.trans_lt hj), colAt_eq F A_pass signOf s hj]
  rcases hij.lt_or_eq with h | rfl
  · exact Fin.le_def.1 (List.pairwise_iff_getElem.1 (sched_order_colour F A_pass signOf s) i j (hij.trans_lt hj) hj h)
  · exact le_rfl

lemma colAt_lt (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m) {j : ℕ}
    (hj : j < (sched F A_pass signOf s).order.length) : colAt F A_pass signOf s j < 4096 := by
  rw [colAt_eq F A_pass signOf s hj]
  exact (sched_consts F A_pass signOf s _).2.2.2.2.1

/-- Two positions with one colour have disjoint boxes. -/
lemma tests_disj (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
    (ht : H.clock s ≤ schedTstar I.B) {i j : ℕ} (hi : i < (sched F A_pass signOf s).order.length)
    (hj : j < (sched F A_pass signOf s).order.length) (hij : i ≠ j) (hc : colAt F A_pass signOf s i = colAt F A_pass signOf s j) :
    Disjoint ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[i]).Q_test
      ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]).Q_test := by
  rw [colAt_eq F A_pass signOf s hi, colAt_eq F A_pass signOf s hj] at hc
  refine I.test_disjoint ht (fun h => hij ?_) (Fin.ext hc) false false
  exact (List.Nodup.getElem_inj_iff (sched_valid F A_pass signOf s).order_nodup).1 h

end Clr

open Classical in
/-- **One colour.** `a` is its first position, `n` the number of its tiles. -/
theorem colour_obs {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
      {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
      {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
      {F : SeedFam P_priv I pSite} {A_pass C_pre : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m}
      {acc : ℕ → FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT} {d st atom fed}
      {A : ℕ → Finset (FullOmega H.L H.m PrivCoord PrivVal)} {av : FullOmega H.L H.m PrivCoord PrivVal → Torus3D H.L → ℝ}
      {B_cap : ℕ} {β ζ η lo up bm : ℝ} (_ : SweepIn C F A_pass C_pre signOf s acc d st atom fed A av B_cap β ζ η lo up bm)
      {E : Type} [Fintype E] {Q : CutSys (Torus3D H.L) E} {R C₁ K₂ S W : ℝ} {p : ℕ}
      (_ : WtIn F A_pass C_pre signOf s B_cap η lo up bm Q R C₁ K₂ S W p) (_ : H.clock s = t) (_ : 0 < (sched F A_pass signOf s).order.length)
      (a n : ℕ) (_ : a + n ≤ (sched F A_pass signOf s).order.length)
      (_ : ∀ i < n, ∀ j < n, colAt F A_pass signOf s (a + i) = colAt F A_pass signOf s (a + j)),
      meanP Q (A (a + n)) (fun ω => accK (H.clock s) (acc (a + n) ω).st (acc (a + n) ω).mass)
          (fun ω => accB (av ω) β (acc (a + n) ω).st (acc (a + n) ω).mass) P_priv ≤
        meanP Q (A a) (fun ω => accK (H.clock s) (acc a ω).st (acc a ω).mass) (fun ω => accB (av ω) β (acc a ω).st (acc a ω).mass) P_priv +
          2 * S * ((1 + C₁) * meanP Q (A a) (fun ω => accK (H.clock s) (acc a ω).st (acc a ω).mass)
            (fun ω => accB (av ω) β (acc a ω).st (acc a ω).mass) P_priv + Fintype.card (Torus3D H.L) * 1) +
          n * ((2 * S + 1) * ((sched F A_pass signOf s).order.length * errT (Fintype.card (Torus3D H.L)) W t)) := by
  filter_upwards [tile_obs hC, src_point hC, self_mem_nhdsWithin] with t h1 h2 ht0
  intro P H PrivCoord _ _ PrivVal _ _ P_priv I pSite F A_pass C_pre signOf s acc d st atom fed A av B_cap β ζ η lo up bm hI E _ Q R C₁ K₂ S W p
    hw ht hlen a n han hcol
  set len := (sched F A_pass signOf s).order.length with hlend
  set q := (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob with hq
  have hq0 : ∀ ω, 0 ≤ q ω := fun ω => Replay.FiniteProductSpace.prob_nonneg _ ω
  have hq1 : ∑ ω, q ω = 1 := Replay.FiniteProductSpace.sum_prob_eq_one _
  have hη : 0 < η := (Real.rpow_pos_of_pos (H.clock_pos s) _).trans_le hI.η0
  have htot : ∀ a b, 0 ≤ Q.tot a b := fun i j => sum_nonneg fun e _ => mul_nonneg (hw.Qok.w0 e) (mul_nonneg (hw.Qok.φ0 e i) (hw.Qok.ψ0 e j))
  have hρ : ∀ a b, 0 ≤ rhoW (dT H.L) R (p + 1) a b := fun i j =>
    add_nonneg zero_le_one (pow_nonneg (div_nonneg (dT_met.nn i j) hw.R0.le) _)
  have hW : 0 ≤ W := (htot 0 0).trans (hw.totW 0 0)
  set e0 := errT (Fintype.card (Torus3D H.L)) W t with he0
  have he : 0 ≤ e0 := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hW (by positivity))
  have hlen1 : (1 : ℝ) ≤ len := by exact_mod_cast hlen
  have hee : e0 ≤ len * e0 := le_mul_of_one_le_left he hlen1
  -- the box of a position
  let B : ℕ → Finset (Torus3D H.L) := fun i =>
    if h : a + i < len then ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[a + i]).Q_test else ∅
  have hBe : ∀ i (h : a + i < len), B i = ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[a + i]).Q_test := fun i h => dite_eq_left h
  have hanti : ∀ i, A (a + i) ⊆ A a := fun i => by
    induction i with
    | zero => exact subset_rfl
    | succ i ih => exact (hI.anti (a + i)).trans ih
  have hanti' : ∀ i j, i ≤ j → A (a + j) ⊆ A (a + i) := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact subset_rfl
    | succ j _ ih => exact (hI.anti (a + j)).trans ih
  have hcon := fun ω (hω : ω ∈ A a) => hI.con hC hη hlen a (by omega) ω hω
  choose! v hv using fun ω hω => (hcon ω hω).1
  have hobs : ∀ (X : Finset (FullOmega H.L H.m PrivCoord PrivVal)) (g : FullOmega H.L H.m PrivCoord PrivVal → ℝ),
      ∑ ω, q ω * (if ω ∈ X then g ω else 0) = ∑ ω ∈ X, q ω * g ω := fun X g => by
    simp only [mul_ite, mul_zero]
    rw [sum_ite_mem, univ_inter]
  have key := colour_step (q := q) hq0 hq1 (n := n) B (fun i hi j hj hij => ?_) hρ (C := C₁) (R₀ := 1) (κ := 2 * S) (ε := len * e0)
    zero_le_one (mul_nonneg zero_le_two hw.S0) (he.trans hee) (Q := Q) htot hw.low (fun i ω => ω ∈ A (a + i))
    (M := fun i ω => accK (H.clock s) (acc (a + i) ω).st (acc (a + i) ω).mass)
    (b := fun i ω => accB (av ω) β (acc (a + i) ω).st (acc (a + i) ω).mass) (fun i _ ω h => hanti i h) (v := v) (η := fun _ => η)
    (fun ω hω => hv ω hω) (fun ω _ i j => sqM_nn _ _) (fun ω hω => (hcon ω hω).2) (fun i hi => ?_) (fun i hi ω hω => ?_)
  · unfold obs at key
    simp only [hobs] at key
    exact key
  · -- disjoint boxes
    have hi' : a + i < len := by omega
    have hj' : a + j < len := by omega
    rw [hBe i hi', hBe j hj']
    exact tests_disj F A_pass signOf s hI.tst hi' hj' (by omega) (hcol i hi j hj)
  · -- one tile
    have hi' : a + i < len := by omega
    unfold obs
    simp only [hobs]
    have k1 := h1 (hI.link (a + i) hi') (hI.acc_eq (a + i)) (hI.acc_eq (a + i + 1)) hI.com (hI.anti (a + i)) (hI.atomA (a + i) hi')
      (hI.ok (a + i) hi') (hI.avA (a + i) hi') _ rfl (hI.sm _) (hI.avOk (a + i) hi') (hI.slots _) (I.K0_sub_test s _ false) hI.ζ1 ht
      (ht ▸ hI.η0) (ht ▸ hI.num) hw.R0 hw.Qok hw.pC hw.cuts hw.low (hw.near _) hw.K2 hw.K21 (hw.dr0 _) (hw.dr _) hw.S0 hw.S1 hw.totW
    refine k1.trans ?_
    have hsum : ∑ ω ∈ A (a + i), q ω * (len * e0) ≤ len * e0 := by
      rw [← sum_mul]
      refine mul_le_of_le_one_left (he.trans hee) ?_
      rw [← hq1]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ => hq0 ω
    refine le_trans ?_ (add_le_add le_rfl hsum)
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    have hsr : wsum Q.tot (pot (boxK ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[a + i]).Q_test
          (accK (H.clock s) (acc (a + i) ω).st (acc (a + i) ω).mass)) (accB (av ω) β (acc (a + i) ω).st (acc (a + i) ω).mass)) +
          (((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[a + i]).Q_test.card : ℝ) ≤
        srcB (rhoW (dT H.L) R (p + 1)) Q 1 (B i) (accK (H.clock s) (acc (a + i) ω).st (acc (a + i) ω).mass)
          (accB (av ω) β (acc (a + i) ω).st (acc (a + i) ω).mass) := by
      rw [hBe i hi']
      unfold srcB
      have h5 := wsum_nn hρ (boxK_nn (B := ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[a + i]).Q_test)
        (M := accK (H.clock s) (acc (a + i) ω).st (acc (a + i) ω).mass) fun _ _ => sqM_nn _ _)
      linarith
    have h6 := mul_le_mul_of_nonneg_left hsr (mul_nonneg zero_le_two hw.S0)
    have h7 := mul_le_mul_of_nonneg_left (add_le_add h6 hee) (hq0 ω)
    have e7 : errT (Fintype.card (Torus3D H.L)) W t = Fintype.card (Torus3D H.L) * (W * (2 * Real.exp (-(1 / t)))) := rfl
    rw [he0, e7] at h7
    rw [he0, e7]
    linarith
  · -- the source at the start of the colour
    have hi' : a + i < len := by omega
    have hstep : ∀ j < i, srcB (rhoW (dT H.L) R (p + 1)) Q 1 (B i) (accK (H.clock s) (acc (a + (j + 1)) ω).st (acc (a + (j + 1)) ω).mass)
          (accB (av ω) β (acc (a + (j + 1)) ω).st (acc (a + (j + 1)) ω).mass) ≤
        srcB (rhoW (dT H.L) R (p + 1)) Q 1 (B i) (accK (H.clock s) (acc (a + j) ω).st (acc (a + j) ω).mass)
          (accB (av ω) β (acc (a + j) ω).st (acc (a + j) ω).mass) + e0 := fun j hj => by
      have hj' : a + j < len := by omega
      obtain ⟨g1, g2, g3, g4, g5⟩ := hI.trial (a + j) hj' ω (hanti' (j + 1) i hj hω)
      have hs := hI.sm (sched F A_pass signOf s).order[a + j]
      refine h2 ht g1 g2 g3 (av ω) β ζ η hs.β0 hs.βq hs.ζ0 hI.ζ1 g4 g5 (ht ▸ hI.η0) (by linarith [hs.η1]) (ht ▸ hI.num) _ Q 1 W hρ hw.rhoWW
        htot hw.totW (B i) (away_of_disjoint g2.geo ?_)
      rw [hBe i hi']
      exact tests_disj F A_pass signOf s hI.tst hi' hj' (by omega) (hcol i hi j (hj.trans hi))
    have k2 := chain_le (f := fun j => srcB (rhoW (dT H.L) R (p + 1)) Q 1 (B i) (accK (H.clock s) (acc (a + j) ω).st (acc (a + j) ω).mass)
      (accB (av ω) β (acc (a + j) ω).st (acc (a + j) ω).mass)) i hstep
    refine k2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ he))
    exact_mod_cast (by omega : i ≤ len)

/-- **The sweep of a stage.** -/
theorem sweep_obs {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
      {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
      {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
      {F : SeedFam P_priv I pSite} {A_pass C_pre : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m}
      {acc : ℕ → FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT} {d st atom fed}
      {A : ℕ → Finset (FullOmega H.L H.m PrivCoord PrivVal)} {av : FullOmega H.L H.m PrivCoord PrivVal → Torus3D H.L → ℝ}
      {B_cap : ℕ} {β ζ η lo up bm : ℝ} (_ : SweepIn C F A_pass C_pre signOf s acc d st atom fed A av B_cap β ζ η lo up bm)
      {E : Type} [Fintype E] {Q : CutSys (Torus3D H.L) E} {R C₁ K₂ S W : ℝ} {p : ℕ}
      (_ : WtIn F A_pass C_pre signOf s B_cap η lo up bm Q R C₁ K₂ S W p) (_ : H.clock s = t) (_ : 0 < (sched F A_pass signOf s).order.length)
      (_ : 4096 * (2 * S * (2 + C₁)) ≤ 1)
      (_ : (sched F A_pass signOf s).order.length * ((2 * S + 1) *
        ((sched F A_pass signOf s).order.length * errT (Fintype.card (Torus3D H.L)) W t)) ≤ 2 * S * Fintype.card (Torus3D H.L)),
      meanP Q (A (sched F A_pass signOf s).order.length)
          (fun ω => accK (H.clock s) (acc (sched F A_pass signOf s).order.length ω).st (acc (sched F A_pass signOf s).order.length ω).mass)
          (fun ω => accB (av ω) β (acc (sched F A_pass signOf s).order.length ω).st (acc (sched F A_pass signOf s).order.length ω).mass) P_priv ≤
        meanP Q (A 0) (fun ω => accK (H.clock s) (acc 0 ω).st (acc 0 ω).mass) (fun ω => accB (av ω) β (acc 0 ω).st (acc 0 ω).mass) P_priv +
          2 * (4096 * (2 * S * (2 + C₁))) * (meanP Q (A 0) (fun ω => accK (H.clock s) (acc 0 ω).st (acc 0 ω).mass)
            (fun ω => accB (av ω) β (acc 0 ω).st (acc 0 ω).mass) P_priv + Fintype.card (Torus3D H.L)) := by
  filter_upwards [colour_obs hC] with t h1
  intro P H PrivCoord _ _ PrivVal _ _ P_priv I pSite F A_pass C_pre signOf s acc d st atom fed A av B_cap β ζ η lo up bm hI E _ Q R C₁ K₂ S W p
    hw ht hlen hsm herr
  set len := (sched F A_pass signOf s).order.length with hlend
  have hη : 0 < η := (Real.rpow_pos_of_pos (H.clock_pos s) _).trans_le hI.η0
  have htot : ∀ a b, 0 ≤ Q.tot a b := fun i j => sum_nonneg fun e _ => mul_nonneg (hw.Qok.w0 e) (mul_nonneg (hw.Qok.φ0 e i) (hw.Qok.ψ0 e j))
  have hW : 0 ≤ W := (htot 0 0).trans (hw.totW 0 0)
  have he0 : 0 ≤ errT (Fintype.card (Torus3D H.L)) W t := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hW (by positivity))
  have hC₁ : 0 ≤ C₁ := (by positivity : (0 : ℝ) ≤ 2 ^ (p + 1)).trans hw.pC
  have hS0 := hw.S0
  set col := colAt F A_pass signOf s with hcol
  let y : ℕ → ℝ := fun j => meanP Q (A j) (fun ω => accK (H.clock s) (acc j ω).st (acc j ω).mass)
    (fun ω => accB (av ω) β (acc j ω).st (acc j ω).mass) P_priv
  have hy : ∀ j ≤ len, 0 ≤ y j := fun j hj => sum_nonneg fun ω hω => by
    obtain ⟨⟨v, hv⟩, hb⟩ := hI.con hC hη hlen j hj ω hω
    exact mul_nonneg (Replay.FiniteProductSpace.prob_nonneg _ ω) (wsum_nn htot (hv.pot_nn fun _ _ => sqM_nn _ _))
  have hD : (0 : ℝ) ≤ Fintype.card (Torus3D H.L) := Nat.cast_nonneg _
  have key := sweep_step (m := 4096) (y := fun c => y (cIx col len c)) (N := fun c => cIx col len (c + 1) - cIx col len c) (κ := 2 * S)
    (C := C₁) (D := Fintype.card (Torus3D H.L)) (ε := len * errT (Fintype.card (Torus3D H.L)) W t) (κ' := 2 * S * (2 + C₁))
    (fun c _ => hy _ (cIx_le c)) hD (fun c _ => ?_) (fun c _ => ?_) (by positivity) hC₁ le_rfl (by exact_mod_cast hsm)
  · have e1 : cIx col len 4096 = len := cIx_top fun j hj => colAt_lt F A_pass signOf s hj
    rw [e1, cIx_zero] at key
    exact_mod_cast key
  · have hle : cIx col len c ≤ cIx col len (c + 1) := cIx_mono (Nat.le_succ c)
    have hca : cIx col len c + (cIx col len (c + 1) - cIx col len c) = cIx col len (c + 1) := Nat.add_sub_cancel' hle
    have hmono := fun i j => colAt_mono F A_pass signOf s i j
    have h2 := h1 hI hw ht hlen (cIx col len c) (cIx col len (c + 1) - cIx col len c) (by rw [hca]; exact cIx_le _) fun i hi j hj => by
      have g1 : cIx col len c + i < cIx col len (c + 1) := by omega
      have g2 : cIx col len c + j < cIx col len (c + 1) := by omega
      exact (cIx_col hmono (Nat.le_add_right _ _) g1).trans (cIx_col hmono (Nat.le_add_right _ _) g2).symm
    rw [hca, mul_one] at h2
    exact h2
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) herr
    have : cIx col len (c + 1) - cIx col len c ≤ len := (Nat.sub_le _ _).trans (cIx_le _)
    exact_mod_cast this

end

end Anderson3D.Msd
