import Anderson3D.ResetAndGeometry
import Anderson3D.PrefixLemma
import Anderson3D.RunRules

/-!
# Greedy level cuts of a resolvent block

On `[-8, 8]` the cuts are the greedy merging of the first dyadic mesh on whose cells the entries of the block
vary by at most `κ δ`; outside, the old level cuts at spacing `δ / 2`.
-/

namespace Anderson3D.GreedyCuts

open Set Anderson3D Anderson3D.ResetGeom Anderson3D.PrefixLemma

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (S : Finset ι) (kf : Factor) (K : ℕ) (δ : ℝ)

/-- The block entries of the resolvent vary by at most `ε` on `[a, b]`, in real and imaginary part. -/
def EntOsc (ε a b : ℝ) : Prop :=
  ∀ E ∈ Icc a b, ∀ e ∈ Icc a b, ∀ i ∈ S, ∀ j ∈ S,
    |((M - (E : ℂ) • 1)⁻¹ i j).re - ((M - (e : ℂ) • 1)⁻¹ i j).re| ≤ ε ∧
    |((M - (E : ℂ) • 1)⁻¹ i j).im - ((M - (e : ℂ) • 1)⁻¹ i j).im| ≤ ε

/-- Dyadic mesh of `[-8, 8]`. -/
def mesh (n k : ℕ) : ℝ := -8 + 16 * k / 2 ^ n

lemma mesh_strictMono (n : ℕ) : StrictMono (mesh n) := fun a b h => by
  unfold mesh
  have : (a : ℝ) < b := by exact_mod_cast h
  gcongr

lemma mesh_zero (n : ℕ) : mesh n 0 = -8 := by unfold mesh; simp

lemma mesh_top (n : ℕ) : mesh n (2 ^ n) = 8 := by
  unfold mesh; push_cast; rw [mul_div_assoc, div_self (by positivity)]; norm_num

lemma mesh_step (n k : ℕ) : mesh n (k + 1) - mesh n k = 16 / 2 ^ n := by
  unfold mesh; push_cast; ring

/-- Number of the old cuts at spacing `δ / 2`. -/
def oldNum (n K : ℕ) : ℕ := 4 * n ^ 3 * (2 * (2 * K) + 1)

/-- The mesh `n` is fine enough. -/
def MeshOK (n : ℕ) : Prop := ∀ k < 2 ^ n, EntOsc M S (kf.val * δ) (mesh n k) (mesh n (k + 1))

open Classical in
/-- The cuts. -/
def matCuts : Finset ℝ :=
  if Fintype.card ι = 0 then ∅ else
    (activeResolventCuts M S (2 * K) (δ / 2)).filter (fun e => 8 < |e|) ∪
      if h : ∃ n : ℕ, MeshOK M S kf δ n then
        (Finset.range (3 * oldNum (Fintype.card ι) K + 2)).image fun k =>
          mesh (Nat.find h) (gidx (EntOsc M S (kf.val * δ)) (mesh (Nat.find h)) (2 ^ Nat.find h) k)
      else ∅

lemma old_card (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (activeResolventCuts M S K δ).card ≤ 4 * Fintype.card ι ^ 3 * (2 * K + 1) := by
  have hv : ∀ E : ℝ, E ∉ Icc (1 : ℝ) 0 := fun E h => absurd (h.1.trans h.2) (by norm_num)
  have h := (resolvent_opNorm_oscillation_le M S K (a := 1) (b := 0) hδ
    (fun E hE => absurd hE (hv E)) (fun E hE => absurd hE (hv E)) fun E hE => absurd hE (hv E)).1
  refine h.trans ?_
  calc _ ≤ 4 * Fintype.card ι ^ 2 * (2 * K + 1) * Fintype.card ι := by
        gcongr
        exact Finset.card_le_univ S
    _ = _ := by ring

/-- **Number of cuts.** -/
theorem matCuts_card {δ : ℝ} (hδ : 0 < δ) :
    (matCuts M S kf K δ).card ≤ 4 * 8 * Fintype.card ι ^ 3 * (2 * K + 1) := by
  classical
  unfold matCuts
  split_ifs with h0 h
  · simp
  all_goals
    have h1 := old_card M S (2 * K) (half_pos hδ)
    have h2 := (Finset.card_filter_le (activeResolventCuts M S (2 * K) (δ / 2)) fun e => 8 < |e|).trans h1
    have h3 : 1 ≤ Fintype.card ι ^ 3 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero h0)
    refine (Finset.card_union_le _ _).trans ?_
  · have h4 := (Finset.card_image_le (s := Finset.range (3 * oldNum (Fintype.card ι) K + 2))
      (f := fun k => mesh (Nat.find h) (gidx (EntOsc M S (kf.val * δ)) (mesh (Nat.find h)) (2 ^ Nat.find h) k))).trans
      (Finset.card_range _).le
    unfold oldNum at h4 ⊢
    refine (Nat.add_le_add h2 h4).trans ?_
    nlinarith only [h3]
  · rw [Finset.card_empty]
    refine (Nat.add_le_add_right h2 0).trans ?_
    nlinarith only [h3, Nat.zero_le (Fintype.card ι ^ 3 * K)]

/-- Entrywise oscillation between the old cuts. -/
lemma old_osc (K : ℕ) {δ a b : ℝ} (hδ : 0 < δ) (hinv : ∀ E : ℝ, IsUnit (M - (E : ℂ) • 1).det)
    (hbd : ∀ E : ℝ, ∀ i ∈ S, ∀ j ∈ S, ‖(M - (E : ℂ) • 1)⁻¹ i j‖ ≤ (K : ℝ) * δ)
    (havoid : ∀ E ∈ Icc a b, E ∉ activeResolventCuts M S K δ) : EntOsc M S δ a b := by
  obtain ⟨-, -, -, hrat⟩ := resolvent_re_im_rational M
  intro E₁ h1 E₂ h2 i hi j hj
  have hre := rational_oscillation_le_of_avoid_cuts (resolventReNumPoly M i j) (resolventDenPoly M) K hδ
    (fun E _ => (hrat E (hinv E)).1.ne')
    (fun E _ => by rw [← ((hrat E (hinv E)).2 i j).1]; exact (Complex.abs_re_le_norm _).trans (hbd E i hi j hj))
    (fun E hE hmem => havoid E hE (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩,
      Finset.mem_union_left _ hmem⟩)) E₁ h1 E₂ h2
  have him := rational_oscillation_le_of_avoid_cuts (resolventImNumPoly M i j) (resolventDenPoly M) K hδ
    (fun E _ => (hrat E (hinv E)).1.ne')
    (fun E _ => by rw [← ((hrat E (hinv E)).2 i j).2]; exact (Complex.abs_im_le_norm _).trans (hbd E i hi j hj))
    (fun E hE hmem => havoid E hE (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩,
      Finset.mem_union_right _ hmem⟩)) E₁ h1 E₂ h2
  rw [← ((hrat E₁ (hinv E₁)).2 i j).1, ← ((hrat E₂ (hinv E₂)).2 i j).1] at hre
  rw [← ((hrat E₁ (hinv E₁)).2 i j).2, ← ((hrat E₂ (hinv E₂)).2 i j).2] at him
  exact ⟨hre, him⟩

lemma EntOsc.mono {M : Matrix ι ι ℂ} {S : Finset ι} {ε ε' a b a' b' : ℝ} (h : EntOsc M S ε a b)
    (hε : ε ≤ ε') (ha : a ≤ a') (hb : b' ≤ b) : EntOsc M S ε' a' b' := fun E hE e he i hi j hj =>
  have h1 := h E ⟨ha.trans hE.1, hE.2.trans hb⟩ e ⟨ha.trans he.1, he.2.trans hb⟩ i hi j hj
  ⟨h1.1.trans hε, h1.2.trans hε⟩

omit [Fintype ι] in
variable {M S} in
lemma entry_continuous [Fintype ι] (hinv : ∀ E : ℝ, IsUnit (M - (E : ℂ) • 1).det) (i j : ι) :
    Continuous fun E : ℝ => (M - (E : ℂ) • 1)⁻¹ i j := by
  have hM : Continuous fun E : ℝ => M - (E : ℂ) • (1 : Matrix ι ι ℂ) :=
    continuous_const.sub (Complex.continuous_ofReal.smul continuous_const)
  have e : (fun E : ℝ => (M - (E : ℂ) • 1)⁻¹ i j) =
      fun E : ℝ => (M - (E : ℂ) • 1).adjugate i j / (M - (E : ℂ) • 1).det := by
    funext E
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', div_eq_inv_mul]
  rw [e]
  exact ((continuous_apply_apply i j).comp hM.matrix_adjugate).div hM.matrix_det fun E => (hinv E).ne_zero

/-- Some mesh satisfies the test. -/
lemma exists_mesh (hinv : ∀ E : ℝ, IsUnit (M - (E : ℂ) • 1).det) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ k < 2 ^ n, EntOsc M S ε (mesh n k) (mesh n (k + 1)) := by
  have hc : ∀ p : ι × ι, Continuous fun E : ℝ => (M - (E : ℂ) • 1)⁻¹ p.1 p.2 := fun p =>
    entry_continuous hinv p.1 p.2
  have hu : UniformContinuousOn (fun E : ℝ => fun p : ι × ι => (M - (E : ℂ) • 1)⁻¹ p.1 p.2) (Icc (-8) 8) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (Continuous.continuousOn (continuous_pi hc))
  obtain ⟨d, hd, H⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < d / 16 by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, fun k hk E hE e he i _ j _ => ?_⟩
  have hstep : mesh n (k + 1) - mesh n k < d := by
    rw [mesh_step, div_eq_mul_inv, ← inv_pow, ← one_div]; linarith only [hn]
  have hlo : -8 ≤ mesh n k := by rw [← mesh_zero n]; exact (mesh_strictMono n).monotone (Nat.zero_le k)
  have hhi : mesh n (k + 1) ≤ 8 := by rw [← mesh_top n]; exact (mesh_strictMono n).monotone hk
  have hdist : dist E e < d := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hE.1, hE.2, he.1, he.2, hstep]
  have h1 := H E ⟨hlo.trans hE.1, hE.2.trans hhi⟩ e ⟨hlo.trans he.1, he.2.trans hhi⟩ hdist
  have h2 := (dist_pi_lt_iff hε).mp h1 (i, j)
  rw [dist_eq_norm] at h2
  have h3 := (Complex.abs_re_le_norm _).trans h2.le
  have h4 := (Complex.abs_im_le_norm _).trans h2.le
  rw [Complex.sub_re] at h3; rw [Complex.sub_im] at h4
  exact ⟨h3, h4⟩

/-- **Between the cuts the entries vary by at most `δ`.** -/
theorem matCuts_osc (hne : Fintype.card ι ≠ 0) {δ a b : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hinv : ∀ E : ℝ, IsUnit (M - (E : ℂ) • 1).det)
    (hbd : ∀ E : ℝ, ∀ i ∈ S, ∀ j ∈ S, ‖(M - (E : ℂ) • 1)⁻¹ i j‖ ≤ (K : ℝ) * δ)
    (havoid : ∀ E ∈ Icc a b, E ∉ matCuts M S kf K δ) : EntOsc M S δ a b := by
  classical
  have hbd' : ∀ E : ℝ, ∀ i ∈ S, ∀ j ∈ S, ‖(M - (E : ℂ) • 1)⁻¹ i j‖ ≤ ((2 * K : ℕ) : ℝ) * (δ / 2) :=
    fun E i hi j hj => (hbd E i hi j hj).trans (le_of_eq (by push_cast; ring))
  have hκδ : 0 < kf.val * δ := mul_pos kf.pos hδ
  have hex : ∃ n : ℕ, MeshOK M S kf δ n := exists_mesh M S hinv hκδ
  set n := Nat.find hex with hn
  have hcell : ∀ k < 2 ^ n, EntOsc M S (kf.val * δ) (mesh n k) (mesh n (k + 1)) := Nat.find_spec hex
  set T := activeResolventCuts M S (2 * K) (δ / 2) with hT
  have hcuts : matCuts M S kf K δ = T.filter (fun e => 8 < |e|) ∪
      (Finset.range (3 * oldNum (Fintype.card ι) K + 2)).image fun k =>
        mesh n (gidx (EntOsc M S (kf.val * δ)) (mesh n) (2 ^ n) k) := by
    unfold matCuts; rw [ite_eq_right hne, dite_eq_left hex]
  rw [hcuts] at havoid
  set g := gidx (EntOsc M S (kf.val * δ)) (mesh n) (2 ^ n) with hg
  have hgcut : ∀ k < 3 * oldNum (Fintype.card ι) K + 2, mesh n (g k) ∉ Icc a b := fun k hk h =>
    havoid _ h (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩))
  have hgr := greedy_cuts (P := EntOsc M S (kf.val * δ)) (mesh_strictMono n) hcell T fun u v _ _ _ huv =>
    (old_osc M S (2 * K) (half_pos hδ) hinv hbd' fun E hE hET => huv E hET hE).mono
      (by linarith only [mul_le_mul_of_nonneg_right kf.lo hδ.le, hδ]) le_rfl le_rfl
  have hTc : T.card ≤ oldNum (Fintype.card ι) K := old_card M S (2 * K) (half_pos hδ)
  have hmono : Monotone g := monotone_nat_of_le_succ fun k => by
    by_cases h : g k < 2 ^ n
    · exact (hgr.2 k h).1.le
    · change _ ≤ gstep _ _ _ (g k)
      unfold gstep; rw [ite_eq_right h]; exact gidx_le hcell k
  have hend : g (3 * oldNum (Fintype.card ι) K + 1) = 2 ^ n :=
    le_antisymm (gidx_le hcell _) (hgr.1.symm.le.trans (hmono (by omega)))
  have hz : g 0 = 0 := rfl
  -- outside the big interval
  have hout : (∀ E ∈ Icc a b, 8 < |E|) → EntOsc M S δ a b := fun h =>
    (old_osc M S (2 * K) (half_pos hδ) hinv hbd' fun E hE hET =>
      havoid E hE (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hET, h E hE⟩))).mono
      (by linarith only [hδ]) le_rfl le_rfl
  have hlo := hgcut 0 (by omega)
  rw [hz, mesh_zero] at hlo
  have hhi := hgcut _ (Nat.lt_succ_self _)
  rw [hend, mesh_top] at hhi
  by_cases h1 : b < -8
  · exact hout fun E hE => by rw [abs_of_neg (by linarith only [hE.2, h1])]; linarith only [hE.2, h1]
  by_cases h2 : 8 < a
  · exact hout fun E hE => by rw [abs_of_pos (by linarith only [hE.1, h2])]; linarith only [hE.1, h2]
  have ha : -8 < a := by by_contra h; exact hlo ⟨not_lt.mp h, not_lt.mp h1⟩
  have hb : b < 8 := by by_contra h; exact hhi ⟨not_lt.mp h2, not_lt.mp h⟩
  -- the last cut below `a`
  have hex2 : ∃ k, b < mesh n (g k) := ⟨3 * oldNum (Fintype.card ι) K + 1, by rw [hend, mesh_top]; exact hb⟩
  have hk1 := Nat.find_spec hex2
  have hk2 : Nat.find hex2 ≤ 3 * oldNum (Fintype.card ι) K + 1 :=
    Nat.find_min' hex2 (by rw [hend, mesh_top]; exact hb)
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex2 = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    rw [h0, hz, mesh_zero] at hk1; linarith only [hk1, ha, hab]
  have hm1 := Nat.find_min hex2 (m := m) (by omega)
  have hma : mesh n (g m) < a := by
    by_contra h; exact hgcut m (by omega) ⟨not_lt.mp h, not_lt.mp hm1⟩
  have hgm : g m < 2 ^ n := by
    by_contra h
    have h3 := (mesh_strictMono n).monotone (not_lt.mp h)
    rw [mesh_top] at h3; linarith only [h3, hma, hab, hb]
  rw [hm] at hk1
  exact (hgr.2 m hgm).2.mono (kf.mul_le hδ.le) hma.le hk1.le

end

end Anderson3D.GreedyCuts
