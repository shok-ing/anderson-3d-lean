import Anderson3D.DiffuDampSmall

/-!
# Removal of the damping: the limit mass is finite

`Ms l` increases in `l`. `fin_mass` : it stays bounded at almost every energy. If `Ms l` were large on a set of energies,
then `T² g d g` would there be a small multiple of `P B 1_{J_l} B P`, so of small approximate rank; then its normalized
Hilbert-Schmidt norm would be small, against the lower bound `μ / (2 C²)`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open Anderson3D.TraceBridge AndersonTools.Traces
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ pr : ℕ → ℝ} {A Lm : ℕ → R.MatF} {K : ℕ → ℝ}
  {μ : ℝ → ℝ} {Ms : ℕ → ℝ → ℝ} {w0 : ℝ → ℂ}

lemma hs_neg {n : Type*} [Fintype n] (X : Matrix n n ℂ) : hsNormSq (-X) = hsNormSq X := by simp [hsNormSq]

lemma dd_op (h : R.Ctx c C θ e δ) (hE : R.Endpoint C pr) {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) : OpNormLe (R.dd n z.1 z.2) C := by
  refine opNormLe_diagonal _ h.C0.le fun x => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, ← hE.W_im n z hz x]
  exact (Complex.abs_im_le_norm _).trans (hE.W_le n z hz x)

/-- One sample: approximate rank of `T² g d g` where `Ms l` is large. -/
lemma rk_large (h : R.Ctx c C θ e δ) (hE : R.Endpoint C pr) {n l : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n)
    (P : Damp.Pth (R.Hn n z.1) z.2 (R.fin n z.1 z.2).D (torusGoodSet (R.L n) (R.fin n z.1 z.2).D l) (A l n z.1 z.2) (Lm l n z.1 z.2) (K l))
    {k Λ ζ ε : ℝ} (hk : 0 < k) (hε : 0 < ε) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ Λ) (hΛ : k * (k * Λ) ≤ ε) (hζC : ζ ≤ C)
    (hT : R.T n ≤ 1 ∧ R.T n * (C * Damp.k5 c C (K l)) ≤ ε) :
    R.rkT (ε + ε + ε) n (R.Bb n z.1 z.2 * R.dd n z.1 z.2 * R.Bb n z.1 z.2) ≤ 2 * R.rkT k n (Bn n z.1 z.2) +
      (ε ^ 2)⁻¹ * R.hsT n (R.Bb n z.1 z.2 * ((ζ : ℂ) • ((A l n z.1 z.2)ᵀ * A l n z.1 z.2) - R.dd n z.1 z.2) * R.Bb n z.1 z.2) := by
  obtain ⟨hs, hb⟩ := sys h hE hz
  obtain ⟨X, x1, x2⟩ := hs.five hT.1 P
  have hΛ0 : 0 ≤ Λ := hζ0.trans hζ
  set B := Bn n z.1 z.2
  have eb : projMat (R.fin n z.1 z.2).D * B * projMat (R.fin n z.1 z.2).D = R.Bb n z.1 z.2 := hb
  rw [eb] at x2
  set b := R.Bb n z.1 z.2
  set Pr := projMat (R.fin n z.1 z.2).D
  set Y := projMat (torusGoodSet (R.L n) (R.fin n z.1 z.2).D l)
  set S := (A l n z.1 z.2)ᵀ * A l n z.1 z.2
  have hP : OpNormLe Pr 1 := Damp.projMat_op _
  have hY : OpNormLe Y 1 := Damp.projMat_op _
  have e1 : b * R.dd n z.1 z.2 * b = (Pr * B * Y) * ((B * Pr) * ((ζ : ℂ) • 1)) + (R.T n : ℂ) • (-(ζ : ℂ) • X) +
      -(b * ((ζ : ℂ) • S - R.dd n z.1 z.2) * b) := by
    have e2 : b * ((ζ : ℂ) • S - R.dd n z.1 z.2) * b = (ζ : ℂ) • (b * S * b) - b * R.dd n z.1 z.2 * b := by
      rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e2, x2, Matrix.mul_smul, mul_one, Matrix.mul_smul, smul_sub, neg_smul, smul_neg, smul_comm (R.T n : ℂ) (ζ : ℂ) X]
    abel
  have r1 : Damp.rk ε ((Pr * B * Y) * ((B * Pr) * ((ζ : ℂ) • 1))) ≤ Damp.rk k B + Damp.rk k B := by
    have o1 : OpNormLe (Pr * ((ζ : ℂ) • (1 : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ))) Λ := by
      have h1 := opNormLe_smul (ζ : ℂ) (Damp.one_op (n := Torus3D (R.L n)))
      rw [Complex.norm_real, Real.norm_of_nonneg hζ0, mul_one] at h1
      have h2 := opNormLe_mul hP h1
      rw [one_mul] at h2; exact opNormLe_mono h2 hζ
    refine (Damp.rk_mono (by positivity) hΛ).trans ((Damp.rk_mul hk.le (by positivity)).trans (Nat.add_le_add ?_ ?_))
    · have h1 := Damp.rk_mul_right (X := Pr * B) hk.le hY
      rw [mul_one] at h1
      refine h1.trans ?_
      have h2 := Damp.rk_mul_left (Y := B) hk.le hP
      rwa [one_mul] at h2
    · rw [mul_assoc B]; exact Damp.rk_mul_right hk.le o1
  have r2 : Damp.rk ε ((R.T n : ℂ) • (-(ζ : ℂ) • X)) = 0 := by
    refine Damp.rk_zero (op_T h.bs hT.2 ?_)
    have h1 := opNormLe_smul (-(ζ : ℂ)) x1
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hζ0] at h1
    exact opNormLe_mono h1 (mul_le_mul_of_nonneg_right hζC x1.1)
  have r3 : R.rkT ε n (-(b * ((ζ : ℂ) • S - R.dd n z.1 z.2) * b)) ≤ (ε ^ 2)⁻¹ * R.hsT n (b * ((ζ : ℂ) • S - R.dd n z.1 z.2) * b) := by
    refine (rkT_hs h.bs hε _).trans (le_of_eq ?_)
    rw [hsT, hsT, hs_neg]
  have r4 : R.rkT (ε + ε + ε) n (b * R.dd n z.1 z.2 * b) ≤ (R.T n * (R.L n : ℝ) ^ 3)⁻¹ *
      ((Damp.rk k B + Damp.rk k B + Damp.rk ε (-(b * ((ζ : ℂ) • S - R.dd n z.1 z.2) * b)) : ℕ) : ℝ) := by
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) (inv_nonneg.2 (TL0 h.bs n).le)
    rw [e1]
    refine (Damp.rk_add (by positivity) hε.le).trans (Nat.add_le_add_right ?_ _)
    refine (Damp.rk_add hε.le hε.le).trans ?_
    rw [r2, add_zero]; exact r1
  refine r4.trans ?_
  have e5 : ∀ (a f : ℕ) (t : ℝ), t * ((a + a + f : ℕ) : ℝ) = 2 * (t * (a : ℝ)) + t * (f : ℝ) := fun a f t => by push_cast; ring
  rw [e5]
  exact add_le_add le_rfl r3

/-- Mean bound for the set of energies with `Ms l > Λ`, uniformly in `l`. -/
theorem mass_level (h : R.Ctx c C θ e δ) (hE : R.Endpoint C pr) (P : R.PathF A Lm K) (hμ : Measurable μ) {m M' : ℝ} (hm0 : 0 < m)
    (hm : ∀ E, m ≤ μ E ∧ μ E ≤ M') (L : R.DLim c C μ A Ms w0) {η : ℝ} (hη : 0 < η) :
    ∃ Λ : ℝ, ∀ l, R.win (fun E => if Λ < Ms l E then μ E / (2 * C ^ 2) else 0) ≤ ENNReal.ofReal η := by
  have hc := h.c0
  have hC := h.C0
  have hM' : 0 < M' := hm0.trans_le ((hm 0).1.trans (hm 0).2)
  obtain ⟨M, hM⟩ : ∃ M, M = c⁻¹ * (C * c⁻¹) := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = (1 + C * c⁻¹) * (C * c⁻¹) := ⟨_, rfl⟩
  obtain ⟨ε, ε0, F, hF, hF0, hX⟩ := tail_pack (R := R) h.bs (M := M) (K1 := K1) (show 0 < η / 4 by positivity)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 3 * M ^ 2 := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  obtain ⟨k, hk, h1⟩ := Bn_tight h hE (show 0 < η / (8 * (κ + 1)) by positivity)
  obtain ⟨ε3, hε3⟩ : ∃ ε3, ε3 = ε / 3 := ⟨_, rfl⟩
  have ε30 : 0 < ε3 := by rw [hε3]; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = k * k * M' / ε3 := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  refine ⟨Λ, fun l => ?_⟩
  have hMs : ∀ E, 0 < Ms l E := fun E => (div_pos (hm0.trans_le (hm E).1) hC).trans_le (L.Ms_low l E)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ → ℝ, ∀ E, ζ E = μ E / Ms l E := ⟨_, fun _ => rfl⟩
  have hζm : Measurable ζ := by rw [funext hζ]; exact hμ.div (L.Ms_meas l)
  have hζC : ∀ E, ζ E ≤ C := fun E => by
    rw [hζ, div_le_iff₀ (hMs E)]; have := L.Ms_low l E; rwa [div_le_iff₀ hC, mul_comm] at this
  have hζ0 : ∀ E, 0 ≤ ζ E := fun E => by rw [hζ]; exact div_nonneg (hm0.le.trans (hm E).1) (hMs E).le
  -- the insertion is exactly balanced
  have b0 : ∀ E, ((ζ E : ℝ) : ℂ) * Ms l E - μ E = 0 := fun E => by
    rw [← Complex.ofReal_mul, hζ, div_mul_cancel₀ _ (hMs E).ne', sub_self]
  have hins : R.Neg0 fun n ω E => max (R.hsT n (R.Bb n ω E * ((ζ E : ℂ) • ((A l n ω E)ᵀ * A l n ω E) - R.dd n ω E) * R.Bb n ω E)) 0 := by
    have h2 := L.insd l (fun E => (ζ E : ℂ)) (Complex.measurable_ofReal.comp hζm)
      ⟨C, fun E => by rw [Complex.norm_real, Real.norm_of_nonneg (hζ0 E)]; exact hζC E⟩
    refine fun ε' hε' => (h2 ε' hε').mono fun n hn => hn.mono (fun z _ => le_of_eq ?_) le_rfl
    simp only [b0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
  have hgm : Measurable fun E => if Λ < Ms l E then μ E / (2 * C ^ 2) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const (L.Ms_meas l)) (hμ.div_const _) measurable_const
  refine det_le h.bs hgm (B := M' / (2 * C ^ 2)) (fun E => ?_) (Eventually.frequently ?_)
  · split_ifs
    · exact div_le_div_of_nonneg_right (hm E).2 (by positivity)
    · positivity
  obtain ⟨q, hq⟩ : ∃ q, q = κ * (ε3 ^ 2)⁻¹ := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  filter_upwards [L.low (η / 4) (by positivity), hins (η / (4 * (q + 1))) (by positivity), pth P l,
    T_small h.bs (C * Damp.k5 c C (K l)) ε30] with n n1 n2 n3 n4
  refine (((n1.add (hF n) (by positivity) (by positivity)).add ((h1 n).smul (c := κ * 2) (by positivity)) (by positivity) (by positivity)).add
    (n2.smul (c := q) hq0) (by positivity) (by positivity)).mono (fun z hz => ?_) ?_
  · obtain ⟨Q, hQ⟩ : ∃ Q, Q = R.Bb n z.1 z.2 * ((ζ z.2 : ℂ) • ((A l n z.1 z.2)ᵀ * A l n z.1 z.2) - R.dd n z.1 z.2) * R.Bb n z.1 z.2 := ⟨_, rfl⟩
    rw [← hQ]
    have p1 := rkT_nonneg h.bs k n (Bn n z.1 z.2)
    have p2 : 0 ≤ max (R.hsT n Q) 0 := le_max_right _ _
    have p3 := le_max_right (μ z.2 / (2 * C ^ 2) - R.hsT n (R.Bb n z.1 z.2 * R.dd n z.1 z.2 * R.Bb n z.1 z.2)) 0
    have p4 := hF0 n z.1 z.2
    split_ifs with hl
    swap
    · positivity
    obtain ⟨hs, hb⟩ := sys h hE hz
    have eb : projMat (R.fin n z.1 z.2).D * Bn n z.1 z.2 * projMat (R.fin n z.1 z.2).D = R.Bb n z.1 z.2 := hb
    have ob : OpNormLe (R.Bb n z.1 z.2) c⁻¹ := by rw [← eb]; exact hs.op_b
    have od := dd_op h hE hz
    have odb := opNormLe_mul od ob
    have b1 := le_max_left (R.hsT n Q) 0
    have b2 := le_max_left (μ z.2 / (2 * C ^ 2) - R.hsT n (R.Bb n z.1 z.2 * R.dd n z.1 z.2 * R.Bb n z.1 z.2)) 0
    -- tails
    have b3 := hX n z.1 z.2 (R.Bb n z.1 z.2 * R.dd n z.1 z.2 * R.Bb n z.1 z.2) (by rw [hM, mul_assoc]; exact opNormLe_mul ob odb) fun a ha => by
      obtain ⟨Θ, S, s1, s2, s3⟩ := hs.b_split (a := a * R.T n) (mul_nonneg ha.le (T0 h.bs n).le)
      rw [eb] at s1
      refine ⟨Θ * (R.dd n z.1 z.2 * R.Bb n z.1 z.2), S * (R.dd n z.1 z.2 * R.Bb n z.1 z.2), ?_, ?_, ?_⟩
      · rw [← add_mul, ← s1, mul_assoc]
      · exact (Matrix.rank_mul_le_left _ _).trans (s2.trans (Nat.le_mul_of_pos_left _ (by norm_num)))
      · refine (Msd.hs_mul_right odb).trans ?_
        refine (mul_le_mul_of_nonneg_right s3 odb.1).trans (le_of_eq ?_)
        rw [hK1]; ring
    -- ranks
    have b4 := rk_large h hE hz (n3 z hz) (k := k) (Λ := M' / Λ) (ζ := ζ z.2) hk ε30 (hζ0 z.2)
      (by rw [hζ]; exact div_le_div₀ hM'.le (hm z.2).2 hΛ0 hl.le) (le_of_eq (by rw [hΛ]; field_simp)) (hζC z.2) n4
    rw [show ε3 + ε3 + ε3 = ε by rw [hε3]; ring, ← hQ] at b4
    have b5 := mul_le_mul_of_nonneg_left b4 hκ0
    have b6 : κ * ((ε3 ^ 2)⁻¹ * R.hsT n Q) ≤ q * max (R.hsT n Q) 0 := by
      rw [← mul_assoc, ← hq]; exact mul_le_mul_of_nonneg_left b1 hq0
    rw [← hκ] at b3
    rw [mul_add] at b5
    linarith
  · have a1 : κ * 2 * (η / (8 * (κ + 1))) ≤ η / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have a2 : q * (η / (4 * (q + 1))) ≤ η / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith

/-- **The limit mass is finite at almost every energy.** -/
theorem fin_mass (h : R.Ctx c C θ e δ) (hE : R.Endpoint C pr) (P : R.PathF A Lm K) (hμ : Measurable μ) {m M' : ℝ} (hm0 : 0 < m)
    (hm : ∀ E, m ≤ μ E ∧ μ E ≤ M') (L : R.DLim c C μ A Ms w0) :
    ∀ᵐ E ∂(volume.restrict (Ioo u v)), ∃ B, ∀ l, Ms l E ≤ B := by
  have hC := h.C0
  choose Λ hΛ using fun j : ℕ => mass_level h hE P hμ hm0 hm L (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity)
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ → ℝ → ℝ≥0∞, ∀ j l E, g j l E = ENNReal.ofReal (if Λ j < Ms l E then μ E / (2 * C ^ 2) else 0) := ⟨_, fun _ _ _ => rfl⟩
  have gm : ∀ j l, Measurable (g j l) := fun j l => by
    rw [funext (hg j l)]
    exact (Measurable.ite (measurableSet_lt measurable_const (L.Ms_meas l)) (hμ.div_const _) measurable_const).ennreal_ofReal
  have mono : ∀ j, Monotone (g j) := fun j => monotone_nat_of_le_succ fun l E => by
    rw [hg, hg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hμ0 : 0 ≤ μ E / (2 * C ^ 2) := div_nonneg (hm0.le.trans (hm E).1) (by positivity)
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans_le (L.Ms_mono l E)) h2
    · exact hμ0
    · exact le_rfl
  have hG : ∀ j, ∫⁻ E in Ioo u v, ⨆ l, g j l E ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := fun j => by
    rw [lintegral_iSup (gm j) (mono j)]
    exact iSup_le fun l => by rw [funext (hg j l)]; exact hΛ j l
  have hH : ∫⁻ E in Ioo u v, ⨅ j, ⨆ l, g j l E = 0 := by
    refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) ?_ fun j =>
      (lintegral_mono fun E => iInf_le _ j).trans (hG j)) zero_le
    have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [ENNReal.ofReal_zero] at this
  rw [lintegral_eq_zero_iff (Measurable.iInf fun j => Measurable.iSup fun l => gm j l)] at hH
  filter_upwards [hH] with E hE0
  by_contra hB
  push Not at hB
  have h1 : ENNReal.ofReal (m / (2 * C ^ 2)) ≤ ⨅ j, ⨆ l, g j l E := le_iInf fun j => by
    obtain ⟨l, hl⟩ := hB (Λ j)
    refine le_trans ?_ (le_iSup _ l)
    rw [hg, ite_eq_left hl]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hm E).1 (by positivity))
  have h2 : (⨅ j, ⨆ l, g j l E) = 0 := hE0
  rw [h2] at h1
  exact absurd h1 (not_le.2 (ENNReal.ofReal_pos.2 (by positivity)))

end RunData

end

end Anderson3D.Diffu
