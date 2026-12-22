import Anderson3D.DiffuPol

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: modulated response of local matrices

`im21`: for local matrices `U`, `V` with columns on the final active set and a slow plane wave `ψ`,
`T ∑_y ψ_y |(U g Vᵀ)_{xy}|²` is `ψ_x (U G U*)_{xx} ⟨(V G V*)_{yy}⟩ / (μ + q·A q)` up to an error that vanishes in first mean.
This is (21) of 09/04.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

section

variable {L : ℕ} [NeZero L]

lemma quad_rank1 (V : Matrix (Torus3D L) (Torus3D L) ℂ) (f : Torus3D L → ℂ) (y : Torus3D L) :
    ((‖(V *ᵥ f) y‖ ^ 2 : ℝ) : ℂ) = (V * Matrix.vecMulVec f (star f) * Vᴴ) y y := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_apply, ← Matrix.star_mulVec, Pi.star_apply, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rfl

lemma pol_rank1 (r : StageRec L) (f : Torus3D L → ℂ) (o : Shape) (i : Torus3D L) :
    pol r (Matrix.vecMulVec f (star f)) o i = ((‖r.row o i ⬝ᵥ f‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : star f ⬝ᵥ star (r.row o i) = star (r.row o i ⬝ᵥ f) := by rw [Matrix.star_dotProduct_star, dotProduct_comm]
  rw [pol, Matrix.vecMulVec_mulVec, h1, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, mul_comm]
  rfl

/-- The response in terms of the measurement kernel, for one sample. -/
theorem resp_id {r : StageRec L} (T : ℝ) {U V : Matrix (Torus3D L) (Torus3D L) ℂ} {kU kV : ℕ} {shU : Fin kU → Shape} {shV : Fin kV → Shape}
    {sU : Fin kU → Site3D} {sV : Fin kV → Site3D} {γU : Fin kU → Torus3D L → ℂ} {γV : Fin kV → Torus3D L → ℂ}
    (hU : ∀ H x, (U * H * Uᴴ) x x = ∑ j, γU j x * pol r H (shU j) (x + projTorus L (sU j)))
    (hV : ∀ H x, (V * H * Vᴴ) x x = ∑ j, γV j x * pol r H (shV j) (x + projTorus L (sV j)))
    (ψ : Torus3D L → ℂ) (f : Torus3D L × Fin (kU + kV) → ℂ) (hf0 : ∀ i j, f (i, Fin.castAdd kV j) = 0)
    (hf : ∀ y j, f (y + projTorus L (sV j), Fin.natAdd kU j) = ψ y * γV j y) (x : Torus3D L) :
    (T : ℂ) * ∑ y, ψ y * ((‖(U * r.g * Vᵀ) x y‖ ^ 2 : ℝ) : ℂ) =
      ∑ j, γU j x * (toC (r.C (Fin.append shU shV) T) *ᵥ f) (x + projTorus L (sU j), Fin.castAdd kV j) := by
  have h1 : ∀ y, (U * r.g * Vᵀ) x y = (V *ᵥ fun a => (U * r.g) x a) y := fun y => by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.transpose_apply, mul_comm]
  have h2 : ∀ o i, r.row o i ⬝ᵥ (fun a => (U * r.g) x a) = (U *ᵥ (r.g *ᵥ r.row o i)) x := fun o i => by
    rw [Matrix.mulVec_mulVec, dotProduct_comm]; rfl
  have h3 : ∀ y, ((‖(U * r.g * Vᵀ) x y‖ ^ 2 : ℝ) : ℂ) = ∑ j, γV j y * ∑ j', γU j' x *
      ((‖r.row (shU j') (x + projTorus L (sU j')) ⬝ᵥ (r.g *ᵥ r.row (shV j) (y + projTorus L (sV j)))‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [h1, quad_rank1, hV]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pol_rank1, h2, quad_rank1, hU]
    congr 1
    exact Finset.sum_congr rfl fun j' _ => by rw [pol_rank1]
  have h4 : ∀ j', (toC (r.C (Fin.append shU shV) T) *ᵥ f) (x + projTorus L (sU j'), Fin.castAdd kV j') =
      ∑ y, ∑ j, (T : ℂ) * ((‖r.row (shU j') (x + projTorus L (sU j')) ⬝ᵥ (r.g *ᵥ r.row (shV j) (y + projTorus L (sV j)))‖ ^ 2 : ℝ) : ℂ) * (ψ y * γV j y) := fun j' => by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Fin.sum_univ_add, Finset.sum_comm (s := Finset.univ (α := Torus3D L))]
    rw [Finset.sum_eq_zero (s := Finset.univ (α := Fin kU)) fun j _ => Finset.sum_eq_zero fun i _ => by rw [hf0, mul_zero], zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (projTorus L (sV j)))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Equiv.coe_addRight, hf]
    congr 1
    change ((T * ‖r.row (Fin.append shU shV (Fin.castAdd kV j')) _ ⬝ᵥ (r.g *ᵥ r.row (Fin.append shU shV (Fin.natAdd kU j)) _)‖ ^ 2 : ℝ) : ℂ) = _
    rw [Fin.append_left, Fin.append_right]; push_cast; ring
  simp only [h3, h4, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin kU))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := Fin kU))]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  ring

end

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ : ℕ → ℝ}

lemma Loc.detC (hB : R.Basic) {a : ℕ → ℂ} {a₀ : ℂ} (ha : Tendsto a atTop (𝓝 a₀)) : R.Loc fun n _ _ _ => a n := by
  refine Loc.of_unif hB (B := ‖a₀‖ + 1) (by positivity) ?_ fun ε hε => ⟨fun _ _ _ _ => a₀, Loc.const hB _, ?_⟩
  · filter_upwards [ha.norm.eventually (gt_mem_nhds (lt_add_one ‖a₀‖))] with n hn z _ x
    exact hn.le
  · filter_upwards [(tendsto_iff_dist_tendsto_zero.1 ha).eventually (gt_mem_nhds hε)] with n hn z _ x
    rw [← dist_eq_norm]; exact hn.le

lemma Neg0.add {f g : ℕ → R.Ω → ℝ → ℝ} (hf : R.Neg0 f) (hg : R.Neg0 g) : R.Neg0 fun n ω E => f n ω E + g n ω E :=
  (hf.van.add hg.van).neg0 (Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ => le_rfl)

lemma Neg0.smul {f : ℕ → R.Ω → ℝ → ℝ} (hf : R.Neg0 f) {a : ℝ} (ha : 0 ≤ a) : R.Neg0 fun n ω E => a * f n ω E :=
  (hf.van.smul ha).neg0 (Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ => le_rfl)

lemma Neg0.mono' {f g : ℕ → R.Ω → ℝ → ℝ} (hf : R.Neg0 f) (hg : ∀ᶠ n in atTop, ∀ z ∈ R.S n, g n z.1 z.2 ≤ f n z.1 z.2) : R.Neg0 g :=
  hf.van.neg0 (Eventually.of_forall fun _ => hg)

variable {q : Fin 3 → ℝ} {ψ : ∀ n, Torus3D (R.L n) → ℂ} {ep : ℕ → Site3D → ℂ}

lemma ep_norm (hψ : R.PhaseT q ψ ep) (n : ℕ) (w : Site3D) : ‖ep n w‖ = 1 := by
  have h1 := congrArg norm (hψ.shift n 0 w)
  rw [norm_mul, hψ.norm_one, hψ.norm_one, mul_one] at h1
  exact h1.symm

lemma ep_tendsto (h : R.Ctx c C θ e δ) (hψ : R.PhaseT q ψ ep) (w : Site3D) : Tendsto (fun n => ep n w) atTop (𝓝 1) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (LocKer.ep_lim h.bs hψ w)

lemma nrm_sum_le {L : ℕ} [NeZero L] {ι α : Type*} [Fintype α] (s : Finset ι) (f : ι → α → ℂ) : nrm L (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, nrm L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact nrm_zero.le
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (nrm_add (f a) fun x => ∑ i ∈ s, f i x).trans (add_le_add le_rfl ih)

/-- **Modulated response of local matrices**, (21). -/
theorem im21 (h : R.Ctx c C θ e δ) (hr : R.Rows e) {μ : ℝ → ℝ} {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (H : R.Hom c C θ μ A) : R.Im21 μ A := by
  intro q ψ ep hψ U V hU hU' hV hV'
  obtain ⟨kU, shU, sU, γU, lU, eU⟩ := polF_mat h hU hU' hU hU'
  obtain ⟨kV, shV, sV, γV, lV, eV⟩ := polF_mat h hV hV' hV hV'
  set sh := Fin.append shU shV with hsh
  set b : Fin (kU + kV) → ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ := Fin.append (fun _ _ _ _ _ => 0)
    (fun j n ω E i => ep n (-sV j) * γV j n ω E (i + projTorus (R.L n) (-sV j))) with hb
  have lb : ∀ m, R.Loc (b m) := fun m => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) m
    · rw [hb, Fin.append_left]; exact Loc.const h.bs 0
    · rw [hb, Fin.append_right]; exact (Loc.detC h.bs (ep_tendsto h hψ _)).mul ((lV j).shift h.pr _)
  have hcol := collapse sh h hr H hψ lb
  -- bounds
  have lU' := lU; have lV' := lV
  choose BU hBU0 hBU _ using lU'
  choose BV hBV0 hBV _ using lV'
  set B : ℝ := ∑ j, BU j + ∑ j, BV j with hBd
  have hsU : 0 ≤ ∑ j, BU j := Finset.sum_nonneg fun j _ => hBU0 j
  have hsV : 0 ≤ ∑ j, BV j := Finset.sum_nonneg fun j _ => hBV0 j
  have hB0 : 0 ≤ B := add_nonneg hsU hsV
  have bU : ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ j x, ‖γU j n z.1 z.2 x‖ ≤ B := by
    filter_upwards [eventually_all.2 hBU] with n hn z hz j x
    exact (hn j z hz x).trans ((Finset.single_le_sum (fun j _ => hBU0 j) (Finset.mem_univ j)).trans (by linarith))
  have bV : ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ j x, ‖γV j n z.1 z.2 x‖ ≤ B := by
    filter_upwards [eventually_all.2 hBV] with n hn z hz j x
    exact (hn j z hz x).trans ((Finset.single_le_sum (fun j _ => hBV0 j) (Finset.mem_univ j)).trans (by linarith))
  set Kη : ℝ := KK c C (kU + kV) * (C / c) with hKη
  have hKη0 : 0 ≤ Kη := by have := h.c0; have := h.C0; rw [hKη]; unfold KK G2; positivity
  set dn : ℕ → ℝ := fun n => ∑ j, ‖ep n (sU j) - 1‖ + ∑ j, ‖ep n (-sV j) - 1‖ with hdn
  have hdn0 : ∀ n, 0 ≤ dn n := fun n => by rw [hdn]; dsimp only; positivity
  have hdnl : Tendsto dn atTop (𝓝 0) := by
    have := (tendsto_finsetSum (Finset.univ (α := Fin kU)) fun j _ => LocKer.ep_lim h.bs hψ (sU j)).add
      (tendsto_finsetSum (Finset.univ (α := Fin kV)) fun j _ => LocKer.ep_lim h.bs hψ (-sV j))
    simpa using this
  have hm := h.m0_pos
  set K7 : ℝ := kU * (B * ((m0 c C)⁻¹ * (Kη * ((kV * (Kη * B) + Kη * B))))) with hK7
  have hK7' : 0 ≤ K7 := by positivity
  refine ((hcol.smul (show 0 ≤ (kU : ℝ) * B by positivity)).add ((Neg0.det h.bs hdnl).smul hK7')).mono' ?_
  filter_upwards [eU, eV, bU, bV] with n eU eV bU bV z hz
  have hk := h.krec hz
  set r := R.fin n z.1 z.2 with hrd
  set P := projTorus (R.L n) with hPd
  set η : Fin (kU + kV) → Torus3D (R.L n) → ℂ := fun m => R.eta sh m n z.1 z.2 with hη
  have hηb : ∀ m x, ‖η m x‖ ≤ Kη := fun m x => eta_le sh h m hz x
  set a : ℂ := (amp μ A q z.2 : ℂ) with ha
  have hab : ‖a‖ ≤ (m0 c C)⁻¹ := by
    obtain ⟨a0, a1⟩ := amp_mem h H q z.2
    rw [ha, Complex.norm_real, Real.norm_of_nonneg a0.le]; exact a1
  set S := R.Sb sh b n z.1 z.2 with hS
  set S0 := cavg (R.L n) fun y => (V n z.1 z.2 * R.Gf n z.1 z.2 * (V n z.1 z.2)ᴴ) y y with hS0
  set Er : Torus3D (R.L n) × Fin (kU + kV) → ℂ := fun l => (toC (r.C sh (R.T n)) *ᵥ fun l' => ψ n l'.1 * b l'.2 n z.1 z.2 l'.1) l - a * S * (ψ n l.1 * η l.2 l.1) with hEr
  -- the quadratic forms in the imaginary part
  have hηU : ∀ x, (U n z.1 z.2 * R.Gf n z.1 z.2 * (U n z.1 z.2)ᴴ) x x = ∑ j, γU j n z.1 z.2 x * η (Fin.castAdd kV j) (x + P (sU j)) := fun x => by
    rw [eU z hz]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hη]; dsimp only
    rw [eta_eq sh h _ hz, hsh, Fin.append_left]
  have hηV : S0 = ∑ j, cavg (R.L n) fun y => γV j n z.1 z.2 y * η (Fin.natAdd kU j) (y + P (sV j)) := by
    rw [hS0, ← cavg_sum]; congr 1; funext x
    rw [eV z hz]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hη]; dsimp only
    rw [eta_eq sh h _ hz, hsh, Fin.append_right]
  have hback : ∀ (x : Torus3D (R.L n)) (w : Site3D), x + P w + P (-w) = x := fun x w => by rw [add_assoc, ← projTorus_add', add_neg_cancel, projTorus_zero', add_zero]
  have hSS : S = ∑ j, ep n (-sV j) * cavg (R.L n) fun y => γV j n z.1 z.2 y * η (Fin.natAdd kU j) (y + P (sV j)) := by
    rw [hS, Sb, Fin.sum_univ_add, Finset.sum_eq_zero fun j _ => ?_, zero_add]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← cavg_smul, ← cavg_shift _ (P (sV j))]
      congr 1; funext y
      rw [hb, Fin.append_right, hback]; ring
    · rw [hb, Fin.append_left]; simp [cavg]
  have hterm : ∀ j, ‖cavg (R.L n) fun y => γV j n z.1 z.2 y * η (Fin.natAdd kU j) (y + P (sV j))‖ ≤ Kη * B := fun j => by
    refine (norm_cavg_le_nrm hB0 fun y => bV z hz j y).trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (nrm_torus_le hKη0 fun y => hηb _ _) hB0
  have hSb : ‖S‖ ≤ kV * (Kη * B) := by
    rw [hSS]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => Kη * B) fun j _ => ?_).trans (le_of_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])))
    rw [norm_mul, ep_norm hψ, one_mul]; exact hterm j
  have hSd : ‖S - S0‖ ≤ (∑ j, ‖ep n (-sV j) - 1‖) * (Kη * B) := by
    rw [hSS, hηV, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← sub_one_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (hterm j) (norm_nonneg _)
  -- decomposition
  have hid : ∀ x, (R.T n : ℂ) * ∑ y, ψ n y * ((‖(U n z.1 z.2 * R.gf n z.1 z.2 * (V n z.1 z.2)ᵀ) x y‖ ^ 2 : ℝ) : ℂ) -
        ψ n x * (U n z.1 z.2 * R.Gf n z.1 z.2 * (U n z.1 z.2)ᴴ) x x * S0 * a =
      ∑ j, (γU j n z.1 z.2 x * Er (x + P (sU j), Fin.castAdd kV j) +
        γU j n z.1 z.2 x * (a * (η (Fin.castAdd kV j) (x + P (sU j)) * (ψ n x * (ep n (sU j) * S - S0))))) := fun x => by
    have h1 := resp_id (r := r) (R.T n) (eU z hz) (eV z hz) (ψ n) (fun l' => ψ n l'.1 * b l'.2 n z.1 z.2 l'.1)
      (fun i j => by dsimp only; rw [hb, Fin.append_left, mul_zero]) (fun y j => by
        dsimp only
        rw [hb, Fin.append_right, hψ.shift]
        change ep n (sV j) * ψ n y * (ep n (-sV j) * γV j n z.1 z.2 (y + P (sV j) + P (-sV j))) = _
        have h2 : ep n (sV j) * ep n (-sV j) = 1 := by
          have h3 := hψ.shift n (y + P (sV j)) (-sV j)
          rw [show y + P (sV j) + projTorus (R.L n) (-sV j) = y from hback y _, hψ.shift] at h3
          have h4 : ψ n y ≠ 0 := norm_ne_zero_iff.1 (by rw [hψ.norm_one]; exact one_ne_zero)
          have h5 : ψ n y * (ep n (sV j) * ep n (-sV j)) = ψ n y * 1 := by rw [mul_one]; conv_rhs => rw [h3]
                                                                           ring
          exact mul_left_cancel₀ h4 h5
        rw [hback]
        linear_combination (ψ n y * γV j n z.1 z.2 y) * h2) x
    change (R.T n : ℂ) * ∑ y, ψ n y * ((‖(U n z.1 z.2 * r.g * (V n z.1 z.2)ᵀ) x y‖ ^ 2 : ℝ) : ℂ) - _ = _
    rw [h1, hηU, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hEr]; dsimp only
    rw [hψ.shift]; ring
  have hEn := nrm_nonneg (L := R.L n) Er
  have h7 : ∀ j, nrm (R.L n) (fun x => γU j n z.1 z.2 x * Er (x + P (sU j), Fin.castAdd kV j) +
      γU j n z.1 z.2 x * (a * (η (Fin.castAdd kV j) (x + P (sU j)) * (ψ n x * (ep n (sU j) * S - S0))))) ≤
      B * nrm (R.L n) Er + B * ((m0 c C)⁻¹ * (Kη * ((kV * (Kη * B) + Kη * B) * dn n))) := fun j => by
    refine (nrm_add (fun x => γU j n z.1 z.2 x * Er (x + P (sU j), Fin.castAdd kV j)) _).trans (add_le_add ?_ ?_)
    · refine (nrm_mul_le (g := fun x => Er (x + P (sU j), Fin.castAdd kV j)) hB0 fun x => ?_).trans (mul_le_mul_of_nonneg_left ?_ hB0)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (bU z hz j x) (norm_nonneg _)
      · rw [nrm_shift (fun x => Er (x, Fin.castAdd kV j))]; exact nrm_slice Er _
    · have h8 : ‖ep n (sU j) * S - S0‖ ≤ (kV * (Kη * B) + Kη * B) * dn n := by
        rw [show ep n (sU j) * S - S0 = (ep n (sU j) - 1) * S + (S - S0) by ring]
        have h9 : ‖ep n (sU j) - 1‖ ≤ dn n := (Finset.single_le_sum (f := fun j => ‖ep n (sU j) - 1‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
        have h10 : ∑ j, ‖ep n (-sV j) - 1‖ ≤ dn n := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        have a1 := mul_le_mul h9 hSb (norm_nonneg _) (hdn0 n)
        have a2 := hSd.trans (mul_le_mul_of_nonneg_right h10 (by positivity))
        linarith
      refine nrm_torus_le (by have := hdn0 n; positivity) fun x => ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hψ.norm_one, one_mul]
      have := hdn0 n
      exact mul_le_mul (bU z hz j x) (mul_le_mul hab (mul_le_mul (hηb _ _) h8 (norm_nonneg _) hKη0) (by positivity) (by positivity)) (by positivity) hB0
  rw [show (fun x => (R.T n : ℂ) * ∑ y, ψ n y * ((‖(U n z.1 z.2 * R.gf n z.1 z.2 * (V n z.1 z.2)ᵀ) x y‖ ^ 2 : ℝ) : ℂ) -
        ψ n x * (U n z.1 z.2 * R.Gf n z.1 z.2 * (U n z.1 z.2)ᴴ) x x * S0 * a) = _ from funext hid]
  refine (nrm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h7 j).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK7]
  ring

end RunData

end

end Anderson3D.Diffu
