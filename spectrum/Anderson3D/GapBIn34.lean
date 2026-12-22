import Anderson3D.GapBIn33
import Anderson3D.GapALegalFormStepE

/-!
# Part B: the far part of the energy record of one deletion step

`slot_far_le`: for a deletion step inside the cascade range `K_0`, the change of the surviving edges
with an end outside `Q_0` (`stepFar`) and the cross error (`crossE`, with constant `v z`, `z ∈ K_0`) are
together at most `farStepC` times the far energy `farPhi` of the tile.  The factor contains
`exp (-μ R)`, `R` the distance of `K_0` to the complement of `Q_0`.
-/

namespace Anderson3D.GapBIn

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegal.MassState Anderson3D.GapALegalForm Anderson3D.GapA.Exec
open AndersonTools TrialUpdates

noncomputable section

section Site

variable {L : ℕ} [NeZero L] {c : FarConst} {Z : Finset (Torus3D L)} {M M' : MassState L}

/-- Constant of the change of one weight. -/
def wtC (κ Pm : ℝ) : ℝ := 5 * κ ^ 2 * Pm ^ 2

lemma wtC_nn (κ Pm : ℝ) : 0 ≤ wtC κ Pm := by unfold wtC; positivity

/-- With an edited end the exponential of the distance is a product of row sizes. -/
lemma exp_le_ee (ν : ℝ) {x y : Torus3D L} (hZ : x ∈ Z ∨ y ∈ Z) :
    Real.exp (-(ν * dR x y)) ≤ expSum ν Z x * expSum ν Z y := by
  have h1e : ∀ z ∈ Z, 1 ≤ expSum ν Z z := fun z hz => by
    have := single_le_expSum ν hz (i := z)
    rw [dR_self, mul_zero, neg_zero, Real.exp_zero] at this; exact this
  rcases hZ with hz | hz
  · rw [dR_comm]
    exact (single_le_expSum ν hz (i := y)).trans
      (le_mul_of_one_le_left (expSum_nonneg _ _ _) (h1e x hz))
  · exact (single_le_expSum ν hz (i := x)).trans
      (le_mul_of_one_le_right (expSum_nonneg _ _ _) (h1e y hz))

/-- Weight of an edge with an edited end, before the step. -/
lemma site_wt_le (h : FarStep c Z M M') {Pm : ℝ} (hP : ∀ i ∈ M.act, 0 ≤ massP M i ∧ massP M i ≤ Pm)
    {x y : Torus3D L} (hx : x ∈ M.act) (hy : y ∈ M.act) (hZ : x ∈ Z ∨ y ∈ Z) :
    massP M x * massP M y * ‖massK M x y‖ ≤ wtC c.κ Pm * (expSum c.ν Z x * expSum c.ν Z y) := by
  have hee := mul_nonneg (expSum_nonneg c.ν Z x) (expSum_nonneg c.ν Z y)
  obtain ⟨p1, p2⟩ := hP x hx
  obtain ⟨q1, q2⟩ := hP y hy
  have hPm := p1.trans p2
  have h1 := (h.massK_le hx hy).trans (mul_le_mul_of_nonneg_left (exp_le_ee c.ν hZ) (sq_nonneg _))
  have h2 := mul_le_mul (mul_le_mul p2 q2 q1 hPm) h1 (norm_nonneg _) (mul_nonneg hPm hPm)
  refine h2.trans ?_
  unfold wtC
  have : 0 ≤ Pm ^ 2 * (c.κ ^ 2 * (expSum c.ν Z x * expSum c.ν Z y)) := by positivity
  linarith

/-- **Change of one weight between survivors.** -/
lemma site_wt_change (h : FarStep c Z M M') {Pm : ℝ}
    (hP : ∀ i ∈ M.act, 0 ≤ massP M i ∧ massP M i ≤ Pm)
    (hP' : ∀ i ∈ M'.act, 0 ≤ massP M' i ∧ massP M' i ≤ Pm)
    {x y : Torus3D L} (hx' : x ∈ M'.act) (hy' : y ∈ M'.act) :
    |massP M' x * massP M' y * ‖massK M' x y‖ - massP M x * massP M y * ‖massK M x y‖| ≤
      wtC c.κ Pm * (expSum c.ν Z x * expSum c.ν Z y) := by
  have hx := h.act_sub hx'
  have hy := h.act_sub hy'
  set ee := expSum c.ν Z x * expSum c.ν Z y with hee_def
  have hee : 0 ≤ ee := mul_nonneg (expSum_nonneg c.ν Z x) (expSum_nonneg c.ν Z y)
  have hch := h.massK_change hx' hy'
  obtain ⟨p1, p2⟩ := hP' x hx'
  obtain ⟨q1, q2⟩ := hP' y hy'
  have hPm := p1.trans p2
  have hX : 0 ≤ Pm ^ 2 * (c.κ ^ 2 * ee) := by positivity
  by_cases hZ : x ∈ Z ∨ y ∈ Z
  · have h1 := (h.massK_le hx hy).trans (mul_le_mul_of_nonneg_left (exp_le_ee c.ν hZ) (sq_nonneg _))
    have h2 := site_wt_le h hP hx hy hZ
    have h3 : ‖massK M' x y‖ ≤ 5 * (c.κ ^ 2 * ee) := by
      have := norm_sub_norm_le (massK M' x y) (massK M x y)
      linarith
    have h4 := mul_le_mul (mul_le_mul p2 q2 q1 hPm) h3 (norm_nonneg _) (mul_nonneg hPm hPm)
    have h5 : 0 ≤ massP M' x * massP M' y * ‖massK M' x y‖ := by positivity
    have h6 : 0 ≤ massP M x * massP M y * ‖massK M x y‖ :=
      mul_nonneg (mul_nonneg (hP x hx).1 (hP y hy).1) (norm_nonneg _)
    rw [abs_le]
    refine ⟨by linarith, ?_⟩
    have h7 : wtC c.κ Pm * ee = Pm * Pm * (5 * (c.κ ^ 2 * ee)) := by unfold wtC; ring
    rw [h7]; linarith
  · rw [not_or] at hZ
    obtain ⟨cx, mx⟩ := h.off x hZ.1
    obtain ⟨cy, my⟩ := h.off y hZ.2
    have ex := massP_congr h.t_eq cx mx
    have ey := massP_congr h.t_eq cy my
    rw [ex] at p1 p2 ⊢
    rw [ey] at q1 q2 ⊢
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg p1 q1)]
    have h3 := (abs_norm_sub_norm_le (massK M' x y) (massK M x y)).trans hch
    have h4 := mul_le_mul (mul_le_mul p2 q2 q1 hPm) h3 (abs_nonneg _) (mul_nonneg hPm hPm)
    refine h4.trans ?_
    unfold wtC; linarith

/-- The gain from an end outside the box. -/
lemma ee_far {μ R : ℝ} (hμ : 0 ≤ μ) {K Q : Finset (Torus3D L)}
    (hR : ∀ x, x ∉ Q → ∀ z ∈ K, R ≤ dR x z) {x y : Torus3D L} (hxy : ¬ (x ∈ Q ∧ y ∈ Q)) :
    expSum (2 * μ) K x * expSum (2 * μ) K y ≤
      Real.exp (-(μ * R)) * (expSum μ K x * expSum μ K y) := by
  have h1 := expSum_nonneg μ K x
  have h2 := expSum_nonneg μ K y
  have hE := (Real.exp_pos (-(μ * R))).le
  by_cases hx : x ∈ Q
  · have h3 := expSum_far hμ (hR y fun h => hxy ⟨hx, h⟩)
    calc _ ≤ expSum μ K x * (Real.exp (-(μ * R)) * expSum μ K y) :=
          mul_le_mul (expSum_mono (by linarith) K x) h3 (expSum_nonneg _ _ _) h1
      _ = _ := by ring
  · have h3 := expSum_far hμ (hR x hx)
    calc _ ≤ (Real.exp (-(μ * R)) * expSum μ K x) * expSum μ K y :=
          mul_le_mul h3 (expSum_mono (by linarith) K y) (expSum_nonneg _ _ _) (mul_nonneg hE h1)
      _ = _ := by ring

lemma expSum_sub (ν : ℝ) {K : Finset (Torus3D L)} (hZK : Z ⊆ K) (x : Torus3D L) :
    expSum ν Z x ≤ expSum ν K x :=
  Finset.sum_le_sum_of_subset_of_nonneg hZK fun _ _ _ => (Real.exp_pos _).le

end Site

section Step

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {A₀ : Finset (Torus3D H.L)} {c : FarConst} {Z : Finset (Torus3D H.L)} {M M' : MassState H.L}

lemma portWt_alive {p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}}
    (h : p ∈ portAlive A₀ M ∧ p' ∈ portAlive A₀ M) : portWt (P := P) A₀ M p p' =
      (Real.sqrt (portMu P.w P.q p) * Real.sqrt (portMu P.w P.q p')) ^ 2 *
        (massP M (portSiteOf p) * massP M (portSiteOf p') * ‖massK M (portSiteOf p) (portSiteOf p')‖) := by
  unfold portWt GapALegalForm.portP portF portK
  simp only [Matrix.of_apply]
  rw [ite_eq_left h, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  ring

lemma sqrt_mu_le (p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) :
    (Real.sqrt (portMu P.w P.q p) * Real.sqrt (portMu P.w P.q p')) ^ 2 ≤ 1 := by
  have h : ∀ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}, Real.sqrt (portMu P.w P.q p) ≤ 1 := fun p => by
    refine Real.sqrt_le_one.2 ?_
    have h1 := P.hwq; have h2 := P.hw_pos; have h3 := P.hq0
    rcases p with p | p
    · change P.w ≤ 1; linarith
    · change P.q ≤ 1; linarith
  exact pow_le_one₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    ((mul_le_mul (h p) (h p') (Real.sqrt_nonneg _) zero_le_one).trans (by norm_num))

/-- The deleted ports sit at edited sites. -/
lemma stepDel_site (h : FarStep c Z M M') {p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}}
    (hp : p ∈ stepDel A₀ M M') : p ∈ portAlive A₀ M ∧ portSiteOf p ∈ Z := by
  unfold stepDel at hp
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hp
  refine ⟨h1, ?_⟩
  by_contra hz
  obtain ⟨g1, g2⟩ := h.off _ hz
  refine h2 (mem_portAlive.2 ?_)
  have h3 := mem_portAlive.1 h1
  have ha := (MassState.act_iff_of_core g1).2 (alive_act h1)
  rcases p with v | v
  · exact ⟨ha, g2.trans h3.2⟩
  · exact ha

/-- Factor of the far part of one step. -/
def farStepC (C μ R Nk : ℝ) : ℝ :=
  C * Real.exp (-(μ * R)) * (4 * (2 * (Nk * Zsum μ)) ^ 2 + 4 * (2 * (Nk * Zsum μ)))

lemma farStepC_nn {C μ R Nk : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ) (hNk : 0 ≤ Nk) : 0 ≤ farStepC C μ R Nk := by
  have := (Zsum_pos hμ).le
  unfold farStepC; positivity

/-- **Far part of one deletion step.** -/
theorem slot_far_le (h : FarStep c Z M M') (hZK : Z ⊆ T.K_0) (hS : portAlive A₀ M' ⊆ portAlive A₀ M)
    {Pm : ℝ} (hP : ∀ i ∈ M.act, 0 ≤ massP M i ∧ massP M i ≤ Pm)
    (hP' : ∀ i ∈ M'.act, 0 ≤ massP M' i ∧ massP M' i ≤ Pm) {μ R Nk : ℝ} (hμ : 0 < μ)
    (hν : c.ν = 2 * μ) (hcard : (T.K_0.card : ℝ) ≤ Nk)
    (hR : ∀ x, x ∉ T.Q_0 → ∀ z ∈ T.K_0, R ≤ dR x z) {z : Torus3D H.L} (hz : z ∈ T.K_0)
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ) :
    |stepFar (P := P) A₀ T M M' f| +
        crossE (boxQ A₀ T) (stepDel A₀ M M') (portWt (P := P) A₀ M) (portAlive A₀ M') f (v z) ≤
      farStepC (wtC c.κ Pm) μ R Nk * farPhi μ T.K_0 T.Q_0 f v := by
  classical
  set Q := boxQ A₀ T with hQdef
  set D := stepDel A₀ M M' with hDdef
  set w0 := portWt (P := P) A₀ M with hw0
  set w1 := portWt (P := P) A₀ M' with hw1
  set C := wtC c.κ Pm * Real.exp (-(μ * R)) with hCdef
  have hC : 0 ≤ C := mul_nonneg (wtC_nn _ _) (Real.exp_pos _).le
  let e : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℝ := fun p => expSum μ T.K_0 (portSiteOf p)
  let A : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℝ := fun p => ‖f p - v z‖ ^ 2
  have he : ∀ p, 0 ≤ e p := fun p => expSum_nonneg _ _ _
  have hA : ∀ p, 0 ≤ A p := fun p => sq_nonneg _
  set S := 2 * (Nk * Zsum μ) with hSdef
  have hZ := (Zsum_pos hμ).le
  have hNk : 0 ≤ Nk := (Nat.cast_nonneg _).trans hcard
  have hS0 : 0 ≤ S := by positivity
  have hsumE : ∑ p, e p ≤ S := by
    have h1 := sum_ports_le (V := (Finset.univ : Finset ({i // i ∈ A₀} ⊕ {i // i ∈ A₀})))
      (Z := Finset.univ) (fun _ _ => Finset.mem_univ _) (f := expSum μ T.K_0) (expSum_nonneg μ T.K_0)
    have h2 := sum_expSum_le hμ T.K_0 Finset.univ
    have h3 := mul_le_mul_of_nonneg_right hcard hZ
    change ∑ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}, expSum μ T.K_0 (portSiteOf p) ≤ _
    linarith
  -- the energy
  set Φ := farPhi μ T.K_0 T.Q_0 f v with hΦ
  have hsplit : ∑ p, e p * A p + ∑ p ∈ Q, A p ≤ Φ := by
    have h1 : ∑ p, farWt μ T.K_0 T.Q_0 (portSiteOf p) * ‖f p - v z‖ ^ 2 ≤ Φ :=
      Finset.single_le_sum (f := fun z => ∑ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀},
        farWt μ T.K_0 T.Q_0 (portSiteOf p) * ‖f p - v z‖ ^ 2)
        (fun z _ => Finset.sum_nonneg fun p _ => mul_nonneg (farWt_nn _ _ _ _) (sq_nonneg _)) hz
    refine le_trans (le_of_eq ?_) h1
    unfold farWt
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    congr 1
  have hEA0 : 0 ≤ ∑ p, e p * A p := Finset.sum_nonneg fun p _ => mul_nonneg (he p) (hA p)
  have hQA0 : 0 ≤ ∑ p ∈ Q, A p := Finset.sum_nonneg fun p _ => hA p
  -- weights off the box
  have hee : ∀ p p', ¬ (p ∈ Q ∧ p' ∈ Q) → wtC c.κ Pm *
      (expSum c.ν Z (portSiteOf p) * expSum c.ν Z (portSiteOf p')) ≤ C * (e p * e p') := fun p p' hn => by
    have hn' : ¬ (portSiteOf p ∈ T.Q_0 ∧ portSiteOf p' ∈ T.Q_0) := fun h => hn
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2⟩⟩
    have h1 := ee_far hμ.le hR hn'
    have h2 := mul_le_mul (expSum_sub c.ν hZK (portSiteOf p)) (expSum_sub c.ν hZK (portSiteOf p'))
      (expSum_nonneg _ _ _) (expSum_nonneg _ _ _)
    rw [hν] at h2 ⊢
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) (wtC_nn c.κ Pm)
    refine h3.trans (le_of_eq ?_)
    rw [hCdef]; ring
  have hfar : ∀ p p', |farW Q D w1 p p' - farW Q D w0 p p'| ≤ C * (e p * e p') := fun p p' => by
    have hnn := mul_nonneg hC (mul_nonneg (he p) (he p'))
    unfold farW
    split_ifs with hc
    · rw [sub_self, abs_zero]; exact hnn
    · rw [not_or, not_or] at hc
      by_cases hal : p ∈ portAlive A₀ M' ∧ p' ∈ portAlive A₀ M'
      · have hal0 := And.intro (hS hal.1) (hS hal.2)
        rw [hw1, hw0, portWt_alive hal, portWt_alive hal0, ← mul_sub, abs_mul,
          abs_of_nonneg (sq_nonneg _)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (sqrt_mu_le p p')).trans ?_
        exact (site_wt_change h hP hP' (alive_act hal.1) (alive_act hal.2)).trans (hee p p' hc.1)
      · have h1 : w1 p p' = 0 := by
          by_contra h1; exact hal (portWt_supp h1)
        have h0 : w0 p p' = 0 := by
          by_contra h0
          obtain ⟨g1, g2⟩ := portWt_supp h0
          refine hal ⟨?_, ?_⟩
          · by_contra g; exact hc.2.1 (Finset.mem_sdiff.2 ⟨g1, g⟩)
          · by_contra g; exact hc.2.2 (Finset.mem_sdiff.2 ⟨g2, g⟩)
        rw [h1, h0, sub_self, abs_zero]; exact hnn
  have hdbl : ∑ p, ∑ p', C * (e p * e p') * A p' ≤ C * (S * ∑ p, e p * A p) := by
    have e1 : ∑ p, ∑ p', C * (e p * e p') * A p' = C * ((∑ p, e p) * ∑ p, e p * A p) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p' _ => by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsumE hEA0) hC
  have b1 : |stepFar (P := P) A₀ T M M' f| ≤ C * (2 * S * ∑ p, e p * A p) := by
    have e1 : stepFar (P := P) A₀ T M M' f =
        (1 / 2 : ℝ) * ∑ p, ∑ p', (farW Q D w1 p p' - farW Q D w0 p p') * ‖f p - f p'‖ ^ 2 := by
      unfold stepFar dirE
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p' _ => by rw [sub_mul]
    rw [e1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 : |∑ p, ∑ p', (farW Q D w1 p p' - farW Q D w0 p p') * ‖f p - f p'‖ ^ 2| ≤
        ∑ p, ∑ p', (2 * (C * (e p * e p') * A p') + 2 * (C * (e p' * e p) * A p)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p' _ => ?_)
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f p - f p'‖)]
      have h2 : ‖f p - f p'‖ ^ 2 ≤ 2 * A p' + 2 * A p := by
        have h3 := norm_sub_le (f p - v z) (f p' - v z)
        rw [sub_sub_sub_cancel_right] at h3
        have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        change _ ≤ 2 * ‖f p' - v z‖ ^ 2 + 2 * ‖f p - v z‖ ^ 2
        nlinarith [sq_nonneg (‖f p - v z‖ - ‖f p' - v z‖)]
      refine (mul_le_mul (hfar p p') h2 (sq_nonneg _)
        (mul_nonneg hC (mul_nonneg (he p) (he p')))).trans (le_of_eq (by ring))
    have h6 : ∑ p, ∑ p', (2 * (C * (e p * e p') * A p') + 2 * (C * (e p' * e p) * A p)) =
        2 * ∑ p, ∑ p', C * (e p * e p') * A p' + 2 * ∑ p, ∑ p', C * (e p' * e p) * A p := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    have h5 : ∑ p, ∑ p', C * (e p' * e p) * A p = ∑ p, ∑ p', C * (e p * e p') * A p' :=
      Finset.sum_comm
    rw [h6, h5] at h1
    linarith
  have b2 : crossE Q D w0 (portAlive A₀ M') f (v z) ≤
      C * (4 * S ^ 2 * ∑ p ∈ Q, A p + 2 * S * ∑ p, e p * A p) := by
    set W := ∑ u ∈ Q ∩ portAlive A₀ M', ‖f u - v z‖ ^ 2 with hW
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hWQ : W ≤ ∑ p ∈ Q, A p := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      fun _ _ _ => sq_nonneg _
    have h1 : crossE Q D w0 (portAlive A₀ M') f (v z) ≤
        ∑ p, ∑ p', C * (e p * e p') * (4 * W + 2 * A p') := by
      have hnn : ∀ p p', 0 ≤ C * (e p * e p') * (4 * W + 2 * A p') := fun p p' =>
        mul_nonneg (mul_nonneg hC (mul_nonneg (he p) (he p'))) (by have := hA p'; linarith)
      unfold crossE
      refine le_trans (Finset.sum_le_sum fun p hp => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) fun p _ _ =>
          Finset.sum_nonneg fun p' _ => hnn p p')
      refine le_trans (Finset.sum_le_sum fun p' hp' => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Qᶜ) fun p' _ _ => hnn p p')
      obtain ⟨g1, g2⟩ := stepDel_site h hp
      have g3 : w0 p p' ≤ C * (e p * e p') := by
        by_cases h0 : w0 p p' = 0
        · rw [h0]; exact mul_nonneg hC (mul_nonneg (he p) (he p'))
        · have hal := portWt_supp h0
          have g4 := site_wt_le h hP (alive_act hal.1) (alive_act hal.2) (Or.inl g2)
          rw [hw0, portWt_alive hal]
          refine (mul_le_of_le_one_left ?_ (sqrt_mu_le p p')).trans
            (g4.trans (hee p p' fun hc => Finset.mem_compl.1 hp' hc.2))
          exact mul_nonneg (mul_nonneg (hP _ (alive_act hal.1)).1 (hP _ (alive_act hal.2)).1)
            (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right g3 (by have := hA p'; change 0 ≤ 4 * W + 2 * A p'; linarith)
    have h2 : ∀ W : ℝ, ∑ p, ∑ p', C * (e p * e p') * (4 * W + 2 * A p') =
        C * (4 * W * ((∑ p, e p) * ∑ p, e p)) + 2 * ∑ p, ∑ p', C * (e p * e p') * A p' := fun W => by
      rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p' _ => by ring
    have hsn : 0 ≤ ∑ p, e p := Finset.sum_nonneg fun p _ => he p
    have h3 : 4 * W * ((∑ p, e p) * ∑ p, e p) ≤ 4 * (∑ p ∈ Q, A p) * (S * S) :=
      mul_le_mul (by linarith) (mul_le_mul hsumE hsumE hsn hS0) (mul_nonneg hsn hsn) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 hC
    rw [h2] at h1
    refine h1.trans ((add_le_add h4 (mul_le_mul_of_nonneg_left hdbl zero_le_two)).trans
      (le_of_eq (by ring)))
  have b3 : C * (2 * S * ∑ p, e p * A p) + C * (4 * S ^ 2 * ∑ p ∈ Q, A p + 2 * S * ∑ p, e p * A p) ≤
      C * ((4 * S ^ 2 + 4 * S) * Φ) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h1 : 0 ≤ 4 * S ^ 2 * ∑ p, e p * A p := by positivity
    have h2 : 0 ≤ 4 * S * ∑ p ∈ Q, A p := by positivity
    have h3 := mul_le_mul_of_nonneg_left hsplit (by positivity : 0 ≤ 4 * S ^ 2 + 4 * S)
    linarith
  refine (add_le_add b1 b2).trans (b3.trans (le_of_eq ?_))
  unfold farStepC; rw [hCdef, hSdef]; ring

end Step

end

end Anderson3D.GapBIn
