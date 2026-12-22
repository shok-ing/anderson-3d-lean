import Anderson3D.MomRunMarks
import Anderson3D.MsdStage

/-!
# Active sites in cubes

* `group_count`: in a cube of side `l` a family of groups with sizes at most `M` and separation `D` has at most
  `M (l / s + 1)^3` sites, if `3 (s - 1) < D`.
* `cover_density`: if the terminal sites are covered as in `InstallCover` and `8 C_met t_k^(-1.03) ≤ l^3`, then at most half of
  every translate of the cube of side `l ≤ L` is terminal.
* `cover_poincare`: the Poincare inequality with density at the scale `R`, in the form used by `Msd.legal_jump`.
* `run_poincare`: the finished run, for every sample and every energy off the cuts, at every stage boundary `n` with
  `t_n ≤ 1/1000` and every scale with `1 ≤ R^2 t_n` and `R ≤ L`. The constant is 144.
-/

namespace Anderson3D.MomRun

open scoped BigOperators
open Finset
open Anderson3D Anderson3D.StageState Anderson3D.GapC Anderson3D.GapCLegal
open AndersonTools TrialUpdates

noncomputable section

/-! ## Cubes in the torus -/

section Cube

variable {L : ℕ}

/-- The point of the torus with the coordinates `c`. -/
def castV (L : ℕ) (c : Fin 3 → ℕ) : Torus3D L := fun i => (c i : ZMod L)

/-- Coordinates of a cube of side `l`. -/
def box (l : ℕ) : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ => range l

lemma mem_box {l : ℕ} {c : Fin 3 → ℕ} : c ∈ box l ↔ ∀ i, c i < l := by simp [box]

lemma card_box (l : ℕ) : (box l).card = l ^ 3 := by simp [box, Fintype.card_piFinset]

lemma castV_inj {l : ℕ} (hl : l ≤ L) : Set.InjOn (castV L) (box l : Set (Fin 3 → ℕ)) := by
  intro c hc d hd h
  rw [mem_coe, mem_box] at hc hd
  funext i
  have h1 : ((c i : ℕ) : ZMod L) = (d i : ℕ) := congrFun h i
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rwa [Nat.mod_eq_of_lt ((hc i).trans_le hl), Nat.mod_eq_of_lt ((hd i).trans_le hl)] at h1

/-- The cube of side `l` as a set of translations. -/
def cube (L l : ℕ) : Finset (Torus3D L) := (box l).image (castV L)

lemma card_cube {l : ℕ} (hl : l ≤ L) : (cube L l).card = l ^ 3 := by
  rw [cube, card_image_of_injOn (castV_inj hl), card_box]

lemma zmodDist_le [NeZero L] (x : ZMod L) {a b n : ℕ} (h1 : a ≤ b + n) (h2 : b ≤ a + n) :
    ResetGeom.zmodDist (x + (a : ZMod L)) (x + (b : ZMod L)) ≤ n := by
  unfold ResetGeom.zmodDist
  rcases le_total b a with h | h
  · refine (min_le_left _ _).trans ?_
    rw [show x + (a : ZMod L) - (x + (b : ZMod L)) = ((a - b : ℕ) : ZMod L) by rw [Nat.cast_sub h]; ring, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  · refine (min_le_right _ _).trans ?_
    rw [show x + (b : ZMod L) - (x + (a : ZMod L)) = ((b - a : ℕ) : ZMod L) by rw [Nat.cast_sub h]; ring, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)

/-- Two points of one cell of side `s` have distance at most `3 (s - 1)`. -/
lemma cell_dist [NeZero L] (x : Torus3D L) {s : ℕ} (hs : 1 ≤ s) {c d : Fin 3 → ℕ} (h : ∀ i, c i / s = d i / s) :
    ResetGeom.torusL1Dist L (x + castV L c) (x + castV L d) ≤ 3 * (s - 1) := by
  unfold ResetGeom.torusL1Dist
  have h1 : ∀ i : Fin 3, ResetGeom.zmodDist ((x + castV L c) i) ((x + castV L d) i) ≤ s - 1 := fun i => by
    have e1 := Nat.div_add_mod (c i) s
    have e2 := Nat.div_add_mod (d i) s
    have m1 := Nat.mod_lt (c i) (show 0 < s by omega)
    have m2 := Nat.mod_lt (d i) (show 0 < s by omega)
    rw [h i] at e1
    exact zmodDist_le (x i) (by omega) (by omega)
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  simp

/-- **Sites of separated groups in a cube.** -/
theorem group_count [NeZero L] {M : ℕ} {D : ℝ} {G : Finset (Finset (Torus3D L))} (hG : SepGroups L M D G) {l s : ℕ}
    (hl : l ≤ L) (hs : 1 ≤ s) (hsD : ((3 * (s - 1) : ℕ) : ℝ) < D) (x : Torus3D L) :
    ((box l).filter fun c => x + castV L c ∈ G.biUnion fun B => B).card ≤ M * (l / s + 1) ^ 3 := by
  classical
  set S := (box l).filter fun c => x + castV L c ∈ G.biUnion fun B => B with hS
  have hm : ∀ {c}, c ∈ S → c ∈ box l ∧ ∃ B ∈ G, x + castV L c ∈ B := fun {c} hc => by
    have := mem_filter.1 hc
    exact ⟨this.1, mem_biUnion.1 this.2⟩
  have h1 := card_le_mul_card_image (f := fun (c : Fin 3 → ℕ) i => c i / s) S M (fun a ha => by
    obtain ⟨c0, hc0, rfl⟩ := mem_image.1 ha
    obtain ⟨_, B0, hB0, hcB0⟩ := hm hc0
    refine le_trans (card_le_card_of_injOn (fun c => x + castV L c) ?_ ?_) (hG.1 B0 hB0)
    · intro c hc
      have hc' := mem_filter.1 (mem_coe.1 hc)
      obtain ⟨_, B, hB, hcB⟩ := hm hc'.1
      by_cases hBB : B = B0
      · rw [hBB] at hcB; exact hcB
      · have h2 := hG.2 B hB B0 hB0 hBB _ hcB _ hcB0
        have h3 := cell_dist x hs (fun i => congrFun hc'.2 i : ∀ i, c i / s = c0 i / s)
        have h4 : (ResetGeom.torusL1Dist L (x + castV L c) (x + castV L c0) : ℝ) ≤ ((3 * (s - 1) : ℕ) : ℝ) := by
          exact_mod_cast h3
        exact absurd (h2.trans h4) (not_le.2 hsD)
    · intro c hc d hd hcd
      exact castV_inj hl (hm (mem_filter.1 (mem_coe.1 hc)).1).1 (hm (mem_filter.1 (mem_coe.1 hd)).1).1
        (add_left_cancel hcd))
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  rw [← card_box]
  refine card_le_card fun a ha => ?_
  obtain ⟨c, hc, rfl⟩ := mem_image.1 ha
  rw [mem_box]
  exact fun i => Nat.lt_succ_of_le (Nat.div_le_div_right (mem_box.1 (hm hc).1 i).le)

/-- The count for `D ≥ 48` in real numbers. -/
lemma group_count_real [NeZero L] {M : ℕ} {D : ℝ} {G : Finset (Finset (Torus3D L))} (hG : SepGroups L M D G)
    (hD : 48 ≤ D) {l : ℕ} (hl : l ≤ L) (x : Torus3D L) :
    (((box l).filter fun c => x + castV L c ∈ G.biUnion fun B => B).card : ℝ) ≤
      (M : ℝ) / D * (l : ℝ) ^ 3 * (3 / 64) + 4 * M := by
  have hD0 : 0 < D := by linarith
  set s := ⌈D / 3⌉₊ with hs
  have hs0 : D / 3 ≤ s := Nat.le_ceil _
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hs2 : (s : ℝ) < D / 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h := group_count hG hl hs1 (by push_cast [Nat.cast_sub hs1]; linarith) x
  have hR : (((box l).filter fun c => x + castV L c ∈ G.biUnion fun B => B).card : ℝ) ≤
      M * (((l / s : ℕ) : ℝ) + 1) ^ 3 := by exact_mod_cast h
  refine hR.trans ?_
  set u : ℝ := ((l / s : ℕ) : ℝ)
  have hu0 : 0 ≤ u := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hu : u ≤ 3 * l / D := by
    refine Nat.cast_div_le.trans ?_
    rw [div_le_div_iff₀ (by linarith) hD0]
    nlinarith
  have h3 : (u + 1) ^ 3 ≤ 4 * u ^ 3 + 4 := by nlinarith [mul_nonneg (by linarith : 0 ≤ u + 1) (sq_nonneg (u - 1))]
  have h4 : u ^ 3 ≤ (3 * l / D) ^ 3 := pow_le_pow_left₀ hu0 hu 3
  have h5 : (3 * l / D) ^ 3 ≤ (l : ℝ) ^ 3 / D * (3 / 256) := by
    rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hD0]
    have e : (0 : ℝ) ≤ (l : ℝ) ^ 3 * D := by positivity
    have : (2304 : ℝ) ≤ D ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this e]
  have h6 : (u + 1) ^ 3 ≤ (l : ℝ) ^ 3 / D * (3 / 64) + 4 := by linarith
  refine (mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg M)).trans (le_of_eq ?_)
  ring

end Cube

/-! ## Density of the active sites -/

variable {P : ScaleParams} {H : HorizonConfig P} {Sc : InstallScales}

/-- **At least half of every cube is active.** -/
theorem cover_density (hNum : InstallNumerics P H Sc) {n : ℕ} (hn : n ≤ H.m) (st : GlobalStageState H.L)
    (hc : InstallCover H.L Sc (outIndex H n) st.terminalSet) {l : ℕ} (hl : l ≤ H.L)
    (hl3 : 8 * (P.C_met * H.clock n ^ (-(103 / 100 : ℝ))) ≤ (l : ℝ) ^ 3) (x : Torus3D H.L) :
    (cube H.L l).card ≤ 2 * ((cube H.L l).filter fun c => x + c ∈ st.activeSet).card := by
  classical
  obtain ⟨G, hG, hcov⟩ := hc
  set A := (box l).filter fun c => x + castV H.L c ∈ st.activeSet
  set Tm := (box l).filter fun c => ¬ x + castV H.L c ∈ st.activeSet with hTm
  have hsplit : A.card + Tm.card = l ^ 3 := by
    rw [← card_box l]; exact card_filter_add_card_filter_not _
  have hsub : Tm ⊆ (outIndex H n).biUnion fun f =>
      (box l).filter fun c => x + castV H.L c ∈ (G f).biUnion fun B => B := by
    intro c hc
    have hc' := mem_filter.1 hc
    have ht : x + castV H.L c ∈ st.terminalSet := by
      rw [GlobalStageState.terminalSet_eq_compl_activeSet]; exact mem_compl.2 hc'.2
    obtain ⟨f, hf, B, hB, hv⟩ := hcov _ ht
    exact mem_biUnion.2 ⟨f, hf, mem_filter.2 ⟨hc'.1, mem_biUnion.2 ⟨B, hB, hv⟩⟩⟩
  have h1 : (Tm.card : ℝ) ≤ ∑ f ∈ outIndex H n,
      (((box l).filter fun c => x + castV H.L c ∈ (G f).biUnion fun B => B).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have h2 := h1.trans (sum_le_sum fun f hf => group_count_real (hG f hf) (hNum.sep_ge n hn f hf) hl x)
  rw [sum_add_distrib] at h2
  have e1 : ∑ f ∈ outIndex H n, (Sc.M f : ℝ) / Sc.D f * (l : ℝ) ^ 3 * (3 / 64) =
      (∑ f ∈ outIndex H n, 6 * (Sc.M f : ℝ) / Sc.D f) * ((l : ℝ) ^ 3 / 128) := by
    rw [sum_mul]; exact sum_congr rfl fun f _ => by ring
  have e2 : ∑ f ∈ outIndex H n, 4 * (Sc.M f : ℝ) = 2 * ∑ f ∈ outIndex H n, 2 * (Sc.M f : ℝ) := by
    rw [mul_sum]; exact sum_congr rfl fun f _ => by ring
  rw [e1, e2] at h2
  have hl0 : (0 : ℝ) ≤ (l : ℝ) ^ 3 := by positivity
  have h3 := mul_le_mul_of_nonneg_right (hNum.slope n hn) (by positivity : 0 ≤ (l : ℝ) ^ 3 / 128)
  have h4 := hNum.add_le n hn
  have h5 : (Tm.card : ℝ) ≤ (l : ℝ) ^ 3 / 2 := by linarith
  have h6 : 2 * Tm.card ≤ l ^ 3 := by
    have : (2 * Tm.card : ℝ) ≤ (l : ℝ) ^ 3 := by linarith
    exact_mod_cast this
  have h7 : ((cube H.L l).filter fun c => x + c ∈ st.activeSet).card = A.card := by
    rw [cube, filter_image, card_image_of_injOn]
    exact (castV_inj hl).mono (coe_subset.2 (filter_subset _ _))
  rw [card_cube hl, h7]
  omega

/-- A point of the cube is reached by at most `3 l` steps. -/
lemma cube_path {L l : ℕ} {c : Torus3D L} (hc : c ∈ cube L l) :
    ∃ p : List (Fin 3), (p.map (torusBasis L)).sum = c ∧ p.length ≤ 3 * l := by
  obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
  rw [mem_box] at hd
  refine ⟨List.replicate (d 0) 0 ++ List.replicate (d 1) 1 ++ List.replicate (d 2) 2, ?_, ?_⟩
  · simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate]
    funext i
    fin_cases i <;> simp [castV, torusBasis]
  · have := hd 0; have := hd 1; have := hd 2
    simp only [List.length_append, List.length_replicate]
    omega

/-- **Poincare inequality with density at the scale `R`**, in the form of the hypothesis `hD` of `Msd.legal_jump`. -/
theorem cover_poincare (hNum : InstallNumerics P H Sc) {n : ℕ} (hn : n ≤ H.m) (st : GlobalStageState H.L)
    (hc : InstallCover H.L Sc (outIndex H n) st.terminalSet) {R : ℝ} (hR1 : 1 ≤ R) (hRL : R ≤ H.L)
    (hR3 : 8 * (P.C_met * H.clock n ^ (-(103 / 100 : ℝ))) ≤ R ^ 3) (v : Torus3D H.L → ℝ) :
    ∑ x, v x ^ 2 ≤ 144 * (∑ x ∈ st.activeSet, v x ^ 2 + R ^ 2 * Msd.gradF Msd.stp v) := by
  classical
  set l := ⌈R⌉₊ with hl
  have h1 : R ≤ l := Nat.le_ceil _
  have h2 : (l : ℝ) ≤ 2 * R := by have := Nat.ceil_lt_add_one (by linarith : 0 ≤ R); linarith
  have hlL : l ≤ H.L := Nat.ceil_le.2 hRL
  have hl0 : 0 < l := Nat.ceil_pos.2 (by linarith)
  have hne : (cube H.L l).Nonempty := card_pos.1 (by rw [card_cube hlL]; positivity)
  have h := Msd.density_poincare (torusBasis H.L) st.activeSet (cube H.L l) hne (l := 3 * l) (fun c hc => cube_path hc)
    (cover_density hNum hn st hc hlL (hR3.trans (pow_le_pow_left₀ (by linarith) h1 3))) v
  have hg : 0 ≤ Msd.gradF (Msd.shF (torusBasis H.L)) v := Msd.gradF_nonneg _ v
  have hS : 0 ≤ ∑ x ∈ st.activeSet, v x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h3 : ((3 * l : ℕ) : ℝ) ^ 2 ≤ 36 * R ^ 2 := by
    push_cast
    have : (l : ℝ) ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 hg
  change _ ≤ 144 * (_ + R ^ 2 * Msd.gradF (Msd.shF (torusBasis H.L)) v)
  linarith

/-- The size condition holds at the scale `t^(-1/2)` for small clocks. -/
lemma size_ok {t R : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 1000) (hR : 0 ≤ R) (hRt : 1 ≤ R ^ 2 * t) :
    8 * (2 * t ^ (-(103 / 100 : ℝ))) ≤ R ^ 3 := by
  have h1 : t ^ (-(1 / 2 : ℝ)) ≤ R := by
    refine (abs_le_of_sq_le_sq' ?_ hR).2
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [inv_eq_one_div, div_le_iff₀ ht]; exact hRt
  have h2 : t ^ (-(3 / 2 : ℝ)) ≤ R ^ 3 := by
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.rpow_nonneg ht.le _) h1 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  have h3 : t ^ (47 / 100 : ℝ) ≤ 1 / 16 := by
    have e : (1 / 1000 : ℝ) ^ (47 / 100 : ℝ) ≤ (1 / 1000 : ℝ) ^ (9 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have e2 : (1 / 1000 : ℝ) ^ (9 / 20 : ℝ) ≤ 1 / 16 := by
      rw [show (9 / 20 : ℝ) = 9 * (1 / 20) by norm_num, Real.rpow_mul (by norm_num)]
      have : (1 / 16 : ℝ) = ((1 / 16 : ℝ) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [this]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    exact (Real.rpow_le_rpow ht.le ht1 (by norm_num)).trans (e.trans e2)
  have h4 : t ^ (-(103 / 100 : ℝ)) = t ^ (47 / 100 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add ht]; norm_num
  have h5 : 0 ≤ t ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
  rw [h4]
  nlinarith [mul_le_mul_of_nonneg_right h3 h5]

/-! ## The finished run -/

section Run

open Anderson3D.Multiscale.MasterRepair3 (FamPred FamAcc)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep Anderson3D.Buf0
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}
variable {z : Hz k} {T : StoredData z.I}
variable (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
  (h4 : JoinRow z T) (h5 : SecondNearRow z T)
  (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS)

lemma C_met_eq (z : Hz k) : z.P.C_met = 2 := rfl

/-- **At least half of every cube of side `l` with `16 t_n^(-1.03) ≤ l^3` is active**, for every sample. -/
theorem run_density (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m) {E : ℝ} (hE : E ∈ Set.Ioo z.P.u z.P.v)
    (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω n hn).cuts : Set ℝ)) {l : ℕ} (hl : l ≤ z.H.L)
    (hl3 : 16 * z.H.clock n ^ (-(103 / 100 : ℝ)) ≤ (l : ℝ) ^ 3) (x : Torus3D z.H.L) :
    (cube z.H.L l).card ≤
      2 * ((cube z.H.L l).filter fun c => x + c ∈ ((run3 L h1 h2 h3 h4 h5 G ω n hn).state E).activeSet).card :=
  cover_density z.coreNum.num hn _ ((run3 L h1 h2 h3 h4 h5 G ω n hn).buf.1.1 E hE hc).1.met hl
    (by rw [C_met_eq]; linarith) x

/-- **The Poincare inequality with density along the run.** -/
theorem run_poincare (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m) (ht : z.H.clock n ≤ 1 / 1000) {E : ℝ}
    (hE : E ∈ Set.Ioo z.P.u z.P.v) (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω n hn).cuts : Set ℝ)) {R : ℝ} (hR0 : 0 ≤ R)
    (hRt : 1 ≤ R ^ 2 * z.H.clock n) (hRL : R ≤ z.H.L) (v : Torus3D z.H.L → ℝ) :
    ∑ x, v x ^ 2 ≤ 144 * (∑ x ∈ ((run3 L h1 h2 h3 h4 h5 G ω n hn).state E).activeSet, v x ^ 2 +
      R ^ 2 * Msd.gradF Msd.stp v) := by
  have hp := z.H.clock_pos n
  have hR1 : 1 ≤ R := by
    by_contra h
    have h' := not_le.1 h
    have : R ^ 2 ≤ 1 := by nlinarith
    nlinarith
  exact cover_poincare z.coreNum.num hn _ ((run3 L h1 h2 h3 h4 h5 G ω n hn).buf.1.1 E hE hc).1.met hR1 hRL
    (by rw [C_met_eq]; exact size_ok hp ht hR0 hRt) v

end Run

end

end Anderson3D.MomRun
