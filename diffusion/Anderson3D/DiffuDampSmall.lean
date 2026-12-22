import Anderson3D.DiffuDampAlg
import Anderson3D.DiffuDampMean
import Anderson3D.DiffuDampLimDef

/-!
# Removal of the damping: smallness up to rank, in first mean

* `pth` : the path reconstruction of one sample from `PathF`.
* `tail_pack` : bounded matrices that are low rank plus a tail have small `hsT` when their approximate rank is small.
* `ins_small` : **(27)** if the insertions of `ζ A_lᵀ A_l - W` vanish as `l → ∞`, then `P B (ζ - W) B` has small approximate
  rank at every level `ε`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open Anderson3D.TraceBridge AndersonTools.Traces
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ pr : ℕ → ℝ} {A Lm : ℕ → R.MatF} {K : ℕ → ℝ}

lemma pth (P : R.PathF A Lm K) (r : ℕ) : ∀ᶠ n in atTop, ∀ z ∈ R.S n,
    Damp.Pth (R.Hn n z.1) z.2 (R.fin n z.1 z.2).D (torusGoodSet (R.L n) (R.fin n z.1 z.2).D r) (A r n z.1 z.2) (Lm r n z.1 z.2) (K r) := by
  filter_upwards [P.dec r, P.op r, P.act r] with n h1 h2 h3 z hz
  obtain ⟨o1, o2, o3, o4⟩ := h2 z hz
  refine Damp.Pth.mk' (Dens.torusHam_symm (R.L n) σ (R.sgn n z.1)) (h1 z hz) ?_ o1 o2 o3 o4
  ext x y
  rw [projMat, Matrix.mul_diagonal]
  split_ifs with hy
  · rw [mul_one]
  · rw [h3 z hz x y hy, mul_zero]

lemma T_small (hB : R.Basic) (k : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, R.T n ≤ 1 ∧ R.T n * k ≤ ε := by
  have h1 := hB.T_lim.mul_const k
  rw [zero_mul] at h1
  filter_upwards [hB.T_lim.eventually (ge_mem_nhds one_pos), h1.eventually (ge_mem_nhds hε)] with n a b using ⟨a, b⟩

lemma op_T (hB : R.Basic) {n : ℕ} {k ε : ℝ} (h : R.T n * k ≤ ε) {X : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ} (hX : OpNormLe X k) :
    OpNormLe ((R.T n : ℂ) • X) ε := by
  have := opNormLe_smul (R.T n : ℂ) hX
  rw [Complex.norm_real, Real.norm_of_nonneg (T0 hB n).le] at this
  exact opNormLe_mono this h

/-- **From approximate rank to `hsT`**, uniformly for all matrices with a common bound and a common tail. -/
theorem tail_pack (hB : R.Basic) {M K1 η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∃ F : ℕ → R.Ω → ℝ → ℝ, (∀ n, R.MeanLe n (F n) η) ∧ (∀ n ω E, 0 ≤ F n ω E) ∧
    ∀ n ω E (X : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ), OpNormLe X M →
      (∀ a > 0, ∃ Θ S, X = Θ + S ∧ Θ.rank ≤ 2 * Damp.cnt (hN (R := R) n ω) (a * R.T n) E ∧
        hsNorm S ≤ K1 * hsNorm (Damp.fn (hN (R := R) n ω) (Damp.ta (a * R.T n) E (R.T n)))) →
      R.hsT n X ≤ 3 * M ^ 2 * R.rkT ε n X + F n ω E := by
  have hpi := Real.pi_pos
  set a := 12 * K1 ^ 2 * Real.pi / η + 1 with ha
  have ha0 : 0 < a := by positivity
  set ε := √(η / (24 * a * Real.pi)) with he
  have he0 : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have he2 : ε ^ 2 = η / (24 * a * Real.pi) := Real.sq_sqrt (by positivity)
  refine ⟨ε, he0, fun n ω E => 6 * ε ^ 2 * ((R.T n * (R.L n : ℝ) ^ 3)⁻¹ * (Damp.cnt (hN (R := R) n ω) (a * R.T n) E : ℝ)) +
    3 * K1 ^ 2 * R.hsT n (Damp.fn (hN (R := R) n ω) (Damp.ta (a * R.T n) E (R.T n))), fun n => ?_, fun n ω E => ?_, fun n ω E X hX h => ?_⟩
  · refine (((cnt_mean hB n ha0).smul (c := 6 * ε ^ 2) (by positivity)).add ((tail_mean hB n ha0).smul (c := 3 * K1 ^ 2) (by positivity))
      (by positivity) (by positivity)).mono (fun _ _ => le_rfl) ?_
    have h1 : 6 * ε ^ 2 * (2 * a * Real.pi) = η / 2 := by rw [he2]; field_simp; norm_num
    have h2 : 3 * K1 ^ 2 * (2 / a * Real.pi) ≤ η / 2 := by
      have : 3 * K1 ^ 2 * (2 / a * Real.pi) = 6 * K1 ^ 2 * Real.pi / a := by field_simp; ring
      rw [this, div_le_iff₀ ha0, ha, mul_add, mul_one]
      have : η / 2 * (12 * K1 ^ 2 * Real.pi / η) = 6 * K1 ^ 2 * Real.pi := by field_simp; ring
      rw [this]; linarith
    linarith
  · have := inv_nonneg.2 (TL0 hB n).le
    have := hsT_nn hB n (Damp.fn (hN (R := R) n ω) (Damp.ta (a * R.T n) E (R.T n)))
    positivity
  · obtain ⟨Θ, S, e1, e2, e3⟩ := h a ha0
    have h1 := Damp.hs_of_rk hX he0.le e1
    have e2' : (Θ.rank : ℝ) ≤ ((2 * Damp.cnt (hN (R := R) n ω) (a * R.T n) E : ℕ) : ℝ) := Nat.cast_le.2 e2
    rw [Nat.cast_mul, Nat.cast_ofNat] at e2'
    set k : ℝ := (Damp.rk ε X : ℝ)
    set k' : ℝ := (Damp.cnt (hN (R := R) n ω) (a * R.T n) E : ℝ)
    set t := hsNorm (Damp.fn (hN (R := R) n ω) (Damp.ta (a * R.T n) E (R.T n)))
    have hk : 0 ≤ k := Nat.cast_nonneg _
    have hr : (Θ.rank : ℝ) ≤ 2 * k' := e2'
    have h2 : hsNormSq X ≤ 3 * (M ^ 2 * k + ε ^ 2 * (2 * k') + K1 ^ 2 * t ^ 2) := by
      rw [← hsNorm_sq]
      have p1 : (M * √k) ^ 2 = M ^ 2 * k := by rw [mul_pow, Real.sq_sqrt hk]
      have p2 : (ε * √(Θ.rank : ℝ)) ^ 2 = ε ^ 2 * Θ.rank := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have p3 : hsNorm S ^ 2 ≤ K1 ^ 2 * t ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (hsNorm_nonneg S) e3 2
      have p4 := pow_le_pow_left₀ (hsNorm_nonneg X) h1 2
      have p5 : ε ^ 2 * (Θ.rank : ℝ) ≤ ε ^ 2 * (2 * k') := mul_le_mul_of_nonneg_left hr (sq_nonneg _)
      have p6 : ∀ x y w : ℝ, (x + y + w) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + w ^ 2) := fun x y w => by
        nlinarith [sq_nonneg (x - y), sq_nonneg (y - w), sq_nonneg (x - w)]
      have p7 := p6 (M * √k) (ε * √(Θ.rank : ℝ)) (hsNorm S)
      rw [p1, p2] at p7
      linarith
    have hT := inv_nonneg.2 (TL0 hB n).le
    refine (mul_le_mul_of_nonneg_left h2 hT).trans (le_of_eq ?_)
    simp only [rkT, hsT, ← hsNorm_sq]; ring

/-- **(27)** -/
theorem ins_small (h : R.Ctx c C θ e δ) (hE : R.Endpoint C pr) (P : R.PathF A Lm K) {ζ : ℝ → ℂ} {Z : ℝ} (hζ : ∀ E, ‖ζ E‖ ≤ Z)
    (hQ : R.Van fun l n ω E => R.hsT n (R.Bb n ω E * (ζ E • ((A l n ω E)ᵀ * A l n ω E) - R.Wd n ω E) * R.Bb n ω E)) {ε : ℝ} (hε : 0 < ε) :
    R.Neg0 fun n ω E => R.rkT ε n (R.PD n ω E * Bn n ω E * (ζ E • 1 - R.Wd n ω E) * Bn n ω E) := fun η hη => by
  have hC := h.C0
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζ 0)
  obtain ⟨ε', he⟩ : ∃ ε', ε' = ε / 4 := ⟨_, rfl⟩
  have he0 : 0 < ε' := by rw [he]; positivity
  obtain ⟨k, hk, h1⟩ := Bn_tight h hE (show 0 < η / 8 by positivity)
  -- choice of `r`
  obtain ⟨ε1, he1⟩ : ∃ ε1, ε1 = ε' / (k * (Z + C)) := ⟨_, rfl⟩
  have he10 : 0 < ε1 := by rw [he1]; positivity
  obtain ⟨r, hr⟩ := (Bn_right h hE he10 (η / 8) (by positivity)).exists
  -- choice of `l`
  obtain ⟨ε2, he2⟩ : ∃ ε2, ε2 = ε' / (k * (Z + 1)) := ⟨_, rfl⟩
  have he20 : 0 < ε2 := by rw [he2]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (ε' ^ 2)⁻¹ * K r ^ 2 := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  obtain ⟨l, hl1, hl2⟩ := ((Bn_right h hE he20 (η / 8) (by positivity)).and ((hQ.smul hκ0) (η / 8) (by positivity))).exists
  filter_upwards [hr, hl1, hl2, pth P r, pth P l, T_small h.bs (Damp.k4 c C Z (K l) (K r)) he0] with n n1 n2 n3 n4 n5 n6
  refine (((((h1 n).smul (c := 2) (by norm_num)).add n1 (by positivity) (by positivity)).add n2 (by positivity) (by positivity)).add n3
    (by positivity) (by positivity)).mono (fun z hz => ?_) (by linarith)
  obtain ⟨hs, hb⟩ := sys h hE hz
  have pr := n4 z hz
  have pl := n5 z hz
  obtain ⟨X, x1, x2⟩ := hs.four n6.1 pr pl (hζ z.2)
  set B := Bn n z.1 z.2 with hBd
  have eW : R.Wd n z.1 z.2 = Matrix.diagonal (R.W n z.1 z.2) := rfl
  have eP : R.PD n z.1 z.2 = projMat (R.fin n z.1 z.2).D := rfl
  have eb : projMat (R.fin n z.1 z.2).D * B * projMat (R.fin n z.1 z.2).D = R.Bb n z.1 z.2 := hb
  have hP := Damp.projMat_op (R.fin n z.1 z.2).D
  have o1 : OpNormLe (ζ z.2 • (1 : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ)) Z := by
    have := opNormLe_smul (ζ z.2) (Damp.one_op (n := Torus3D (R.L n)))
    rw [mul_one] at this; exact opNormLe_mono this (hζ _)
  have o2 := opNormLe_sub o1 hs.W_op
  -- outside `J_r`
  have t1 : Damp.rk ε' (projMat (R.fin n z.1 z.2).D * B * (ζ z.2 • 1 - Matrix.diagonal (R.W n z.1 z.2)) * (B * (1 - projMat (torusGoodSet (R.L n) (R.fin n z.1 z.2).D r)))) ≤
      Damp.rk k B + Damp.rk ε1 (B * (1 - R.YJ r n z.1 z.2)) := by
    have := Damp.rk_mul (X := projMat (R.fin n z.1 z.2).D * B * (ζ z.2 • 1 - Matrix.diagonal (R.W n z.1 z.2)))
      (Y := B * (1 - projMat (torusGoodSet (R.L n) (R.fin n z.1 z.2).D r))) (ε := k * (Z + C)) (K := ε1) (by positivity) he10.le
    rw [show k * (Z + C) * ε1 = ε' by rw [he1]; field_simp] at this
    refine this.trans (Nat.add_le_add_right ?_ _)
    refine (Damp.rk_mul_right hk.le o2).trans ?_
    have := Damp.rk_mul_left (Y := B) hk.le hP
    rwa [one_mul] at this
  -- outside `J_l`
  have t2 : Damp.rk ε' (ζ z.2 • (projMat (R.fin n z.1 z.2).D * (B * (1 - projMat (torusGoodSet (R.L n) (R.fin n z.1 z.2).D l))) *
      (B * projMat (torusGoodSet (R.L n) (R.fin n z.1 z.2).D r)))) ≤ Damp.rk ε2 (B * (1 - R.YJ l n z.1 z.2)) + Damp.rk k B := by
    have e1 : ζ z.2 • (projMat (R.fin n z.1 z.2).D * (B * (1 - projMat (torusGoodSet (R.L n) (R.fin n z.1 z.2).D l))) *
        (B * projMat (torusGoodSet (R.L n) (R.fin n z.1 z.2).D r))) = (projMat (R.fin n z.1 z.2).D * (B * (1 - projMat (torusGoodSet (R.L n) (R.fin n z.1 z.2).D l)))) *
        (B * (projMat (torusGoodSet (R.L n) (R.fin n z.1 z.2).D r) * (ζ z.2 • (1 : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ)))) := by
      rw [Matrix.mul_smul, mul_one, Matrix.mul_smul, Matrix.mul_smul]
    have o3 := opNormLe_mono (opNormLe_mul (Damp.projMat_op (torusGoodSet (R.L n) (R.fin n z.1 z.2).D r)) o1) (show 1 * Z ≤ Z + 1 by linarith)
    have := Damp.rk_mul (X := projMat (R.fin n z.1 z.2).D * (B * (1 - projMat (torusGoodSet (R.L n) (R.fin n z.1 z.2).D l))))
      (Y := B * (projMat (torusGoodSet (R.L n) (R.fin n z.1 z.2).D r) * (ζ z.2 • (1 : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ))))
      (ε := ε2) (K := k * (Z + 1)) he20.le (by positivity)
    rw [show ε2 * (k * (Z + 1)) = ε' by rw [he2]; field_simp, ← e1] at this
    refine this.trans (Nat.add_le_add ?_ (Damp.rk_mul_right hk.le o3))
    have := Damp.rk_mul_left (Y := B * (1 - projMat (torusGoodSet (R.L n) (R.fin n z.1 z.2).D l))) he20.le hP
    rwa [one_mul] at this
  -- the insertion
  have t3 : R.rkT ε' n (R.Bb n z.1 z.2 * (ζ z.2 • ((A l n z.1 z.2)ᵀ * A l n z.1 z.2) - Matrix.diagonal (R.W n z.1 z.2)) * R.Bb n z.1 z.2 * (A r n z.1 z.2)ᵀ) ≤
      κ * R.hsT n (R.Bb n z.1 z.2 * (ζ z.2 • ((A l n z.1 z.2)ᵀ * A l n z.1 z.2) - R.Wd n z.1 z.2) * R.Bb n z.1 z.2) := by
    refine (rkT_hs h.bs he0 _).trans ?_
    rw [hκ]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg ε'))) (le_of_eq (mul_assoc _ _ _).symm)
    rw [hsT, hsT, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (TL0 h.bs n).le)
    rw [mul_comm]
    exact hsNormSq_mul_le_hsNormSq_mul_opNormSq pr.o2
  have t4 := Damp.rk_zero (op_T h.bs n6.2 x1)
  have t5 : R.rkT ε n (R.PD n z.1 z.2 * B * (ζ z.2 • 1 - R.Wd n z.1 z.2) * B) ≤ (R.T n * (R.L n : ℝ) ^ 3)⁻¹ *
      ((Damp.rk k B + Damp.rk ε1 (B * (1 - R.YJ r n z.1 z.2)) + (Damp.rk ε2 (B * (1 - R.YJ l n z.1 z.2)) + Damp.rk k B) +
        Damp.rk ε' (R.Bb n z.1 z.2 * (ζ z.2 • ((A l n z.1 z.2)ᵀ * A l n z.1 z.2) - Matrix.diagonal (R.W n z.1 z.2)) * R.Bb n z.1 z.2 * (A r n z.1 z.2)ᵀ) : ℕ) : ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (TL0 h.bs n).le)
    have e4 : ε = ε' + ε' + ε' + ε' := by rw [he]; ring
    rw [eP, eW, x2, eb, e4]
    refine Nat.cast_le.2 ?_
    refine (Damp.rk_add (by positivity) he0.le).trans ?_
    rw [t4, add_zero]
    refine (Damp.rk_add (by positivity) he0.le).trans (Nat.add_le_add_right ?_ _)
    exact (Damp.rk_add he0.le he0.le).trans (Nat.add_le_add t1 t2)
  refine t5.trans ?_
  have e5 : ∀ (a b c f : ℕ) (t : ℝ), t * ((a + b + (c + a) + f : ℕ) : ℝ) = 2 * (t * (a : ℝ)) + t * (b : ℝ) + t * (c : ℝ) + t * (f : ℝ) := fun a b c f t => by
    push_cast; ring
  rw [e5]
  exact add_le_add le_rfl t3

end RunData

end

end Anderson3D.Diffu
