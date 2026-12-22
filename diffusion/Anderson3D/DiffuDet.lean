import Anderson3D.DiffuMarks

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: the action of the final kernel against the frozen minimum, for one array

`resp_det` collects the deterministic estimates: if `v₁` reaches the frozen minimum `J` up to `ε₀` and no admissible
field is below `J - ε₀`, then `F β` is close to `p v₁`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ComplexConjugate Matrix

noncomputable section

/-- Removed sites. -/
def rem {L : ℕ} [NeZero L] (rs rm : StageRec L) : ℝ := avg L fun x => if x ∈ rs.D ∧ x ∉ rm.D then 1 else 0

lemma rem_nonneg {L : ℕ} [NeZero L] (rs rm : StageRec L) : 0 ≤ rem rs rm := avg_nonneg fun x => by positivity

/-- Sensitivity of the mass term to the coefficient. -/
def Kmass (P Rv B : ℝ) : ℝ := P * (Rv * (2 * B + 2 * P * Rv))

lemma mass_diff {β v : ℂ} {p q P Rv B : ℝ} (hβ : ‖β‖ ≤ B) (hv : ‖v‖ ≤ Rv) (hp : 0 ≤ p) (hpP : p ≤ P) (hq : 0 ≤ q) (hqP : q ≤ P) : ‖β - p * v‖ ^ 2 ≤ ‖β - q * v‖ ^ 2 + |p - q| * (Rv * (2 * B + 2 * P * Rv)) := by
  have hRv := (norm_nonneg v).trans hv
  have h1 : ∀ r : ℝ, 0 ≤ r → r ≤ P → ‖β - r * v‖ ≤ B + P * Rv := fun r h0 h1 => by
    refine (norm_sub_le _ _).trans (add_le_add hβ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_mul h1 hv (norm_nonneg _) (h0.trans h1)
  have h2 : ‖β - p * v‖ ≤ ‖β - q * v‖ + |p - q| * Rv := by
    have e : β - p * v = (β - q * v) + ((q - p : ℝ) : ℂ) * v := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  have h3 := h1 p hp hpP
  have h4 := h1 q hq hqP
  have h5 : 0 ≤ |p - q| * Rv := by positivity
  have h6 : (‖β - p * v‖ - ‖β - q * v‖) * (‖β - p * v‖ + ‖β - q * v‖) ≤ |p - q| * Rv * (2 * B + 2 * P * Rv) := by
    refine (mul_le_mul_of_nonneg_right (show _ ≤ |p - q| * Rv by linarith) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) h5)
  nlinarith

section

variable {Env : Type*} [TopologicalSpace Env] [AddAction Site3D Env] [ContinuousConstVAdd Site3D Env]
  {L : ℕ} [NeZero L] {rs rm : StageRec L} {X : Torus3D L → Env} {mD mA md : C(Env, ℝ)} {mg : Site3D → C(Env, ℂ)} {c C : ℝ}

/-- The mass part of the fixed-stage functional. -/
lemma ms_sum {T e : ℝ} (hf : FinRec rm T c C e c) {α : ℝ} (hα : α < 1) (β v : Torus3D L → ℂ) :
    ∑ x, ms rm α x * ‖β x / rm.p x - v x‖ ^ 2 =
      (1 - α)⁻¹ * (∑ x, ‖β x - rm.p x * v x‖ ^ 2 - ∑ x, if x ∈ rm.D then 0 else ‖β x‖ ^ 2) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hα2 : 0 < 1 - α := by linarith
  by_cases hx : x ∈ rm.D
  · have hp : 0 < rm.p x := (div_pos hf.c0 hf.C0).trans_le (hf.p_bounds hx).1
    have hpc : (rm.p x : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have e1 : β x - rm.p x * v x = rm.p x * (β x / rm.p x - v x) := by field_simp
    rw [ite_eq_left hx, sub_zero, e1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ms]; field_simp
  · rw [ite_eq_right hx, ms, hf.p_zero hx]; simp

lemma resp_alg {N G1 G2 M1 M2 A1 A2 Off J ε S1 S2 D B α r : ℝ} (hN : 0 ≤ N) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hα0 : 0 ≤ α)
    (hα : α ≤ ε) (hr1 : r ≤ 1 + ε) (hr0 : 1 - ε ≤ r) (hG1 : 0 ≤ G1) (hG2 : 0 ≤ G2)
    (hA1 : (1 - ε) * A1 ≤ r * (N * G1)) (hA2 : r * (N * G2) ≤ A2)
    (hO1 : Off ≤ M1) (hO2 : Off ≤ M2) (hO : 0 ≤ Off) (hS1 : M1 ≤ S1 + N * D) (hS2 : S2 ≤ M2 + N * D) (hD : 0 ≤ D)
    (hJ1 : N * G1 + S1 ≤ N * (J + ε)) (hJ2 : N * (J - ε) ≤ N * G2 + S2) (hJB : J ≤ B ^ 2) :
    (A1 + (1 - α)⁻¹ * (M1 - Off)) - (A2 + (1 - α)⁻¹ * (M2 - Off)) ≤ N * (4 * ε * B ^ 2 + 3 * (ε + D)) := by
  have hi : (1 - α)⁻¹ ≤ 1 + 3 * ε := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have hi2 : 1 ≤ (1 - α)⁻¹ := by rw [one_le_inv₀ (by linarith)]; linarith
  have a1 : A1 ≤ (1 + 3 * ε) * (N * G1) := by
    have h0 : 0 ≤ N * G1 := mul_nonneg hN hG1
    have h1 : (1 - ε) * A1 ≤ (1 - ε) * ((1 + 3 * ε) * (N * G1)) := by
      refine hA1.trans ?_
      have : r ≤ (1 - ε) * (1 + 3 * ε) := by nlinarith
      calc r * (N * G1) ≤ (1 - ε) * (1 + 3 * ε) * (N * G1) := mul_le_mul_of_nonneg_right this h0
        _ = _ := by ring
    exact le_of_mul_le_mul_left h1 (by linarith)
  have a2 : (1 - α)⁻¹ * (M1 - Off) ≤ (1 + 3 * ε) * (M1 - Off) := mul_le_mul_of_nonneg_right hi (by linarith)
  have a3 : (1 - ε) * (N * G2) ≤ A2 := (mul_le_mul_of_nonneg_right hr0 (mul_nonneg hN hG2)).trans hA2
  have a4 : (1 - ε) * (M2 - Off) ≤ (1 - α)⁻¹ * (M2 - Off) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have b1 : (1 + 3 * ε) * (N * G1 + M1 - Off) ≤ (1 + 3 * ε) * (N * (J + ε) + N * D - Off) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have b2 : (1 - ε) * (N * (J - ε) - N * D - Off) ≤ (1 - ε) * (N * G2 + M2 - Off) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have b3 : 0 ≤ 4 * ε * Off := by positivity
  have b4 : 4 * ε * (N * J) ≤ 4 * ε * (N * B ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJB hN) (by positivity)
  have b5 : 2 * ε * (N * (ε + D)) ≤ 1 * (N * (ε + D)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

theorem resp_det (hM : MarkRec rs X mD mA md mg c C) {T e₁ : ℝ} (hf : FinRec rm T c C e₁ c) (hsub : rm.D ⊆ rs.D)
    {τ ts η ε₀ bθ δF s₀ B A₁ J : ℝ} (hτ : 0 < τ) (hts : 0 < ts) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hε : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1 / 4) (hα : T / ts ≤ ε₀) (hρ0 : 1 - ε₀ ≤ (ts / τ) ^ 2) (hρ1 : (ts / τ) ^ 2 ≤ 1 + ε₀)
    (hbs : ∀ z, rs.Neutral z → DBdd (rs.dir ts) z) (hbθ : 0 < bθ)
    (hup : ∀ z, rs.Neutral z → rs.inv ts z ≤ C * (Traces.vecNormSq z + bθ * torusInvLap L z))
    (hcmp : ∀ z, rm.Neutral z → (1 - η) * (T / ts * rs.inv ts z + (1 - T / ts) * ∑ x, ‖z x‖ ^ 2 / rm.p x ^ 2) ≤ rm.inv T z ∧
      rm.inv T z ≤ (1 + η) * (T / ts * rs.inv ts z + (1 - T / ts) * ∑ x, ‖z x‖ ^ 2 / rm.p x ^ 2))
    {r : ℕ} (hcov : ∀ x, ∃ w : Site3D, siteNorm w ≤ r ∧ x + projTorus L w ∈ rs.D)
    {F : Finset Site3D} {bt : Site3D → ℝ} (hb : ∀ w y, ‖mg w y‖ ^ 2 ≤ bt w)
    (hF : ∀ G : Finset Site3D, Disjoint G F → ∑ w ∈ G, siteNorm w ^ 2 * bt w ≤ δF)
    (hκ : ts * C ^ 2 * δF * Kext r bθ C / 2 ≤ ε₀) (hs0 : 0 ≤ s₀)
    (hp : ∀ x, |rs.p x - rm.p x| ≤ C / c * (s₀ + if x ∈ rs.D ∧ x ∉ rm.D then 1 else 0))
    (hB : 0 ≤ B) {b : C(Env, ℂ)} {ψ : Torus3D L → ℂ} (hψ : ∀ x, ‖ψ x * b (X x)‖ ≤ B)
    {v₁ : Torus3D L → ℂ} (hv₁ : ∀ x, ‖v₁ x‖ ≤ A₁) (hA₁ : 0 ≤ A₁) (hJB : J ≤ B ^ 2)
    (hJ1 : Jf L T X F (cM τ md mg) (pM c hf.c0 mA md) b ψ v₁ ≤ J + ε₀)
    (hJ2 : ∀ v : Torus3D L → ℂ, (∀ x, ‖v x‖ ≤ 2 * (B / (c / C))) →
      (∀ j, avg L (fun x => ‖v (x + projTorus L (bv j)) - v x‖ ^ 2) ≤ Kext r bθ C * (2 * B ^ 2) * (T / ts)) →
      J - ε₀ ≤ Jf L T X F (cM τ md mg) (pM c hf.c0 mA md) b ψ v) :
    avg L (fun x => ‖rapp (rm.F T) (fun x => ψ x * b (X x)) x - rm.p x * v₁ x‖ ^ 2) ≤
      Kfin c C c B * ((η + T / ts + e₁) + (4 * ε₀ * B ^ 2 + 3 * (ε₀ + Kmass (C / c) (A₁ + 2 * (B / (c / C))) B * (s₀ + rem rs rm)))) := by
  have hc := hf.c0
  have hC := hf.C0
  have hT := hf.T0
  have hα0 : 0 < T / ts := by positivity
  have hN : (0 : ℝ) < (L : ℝ) ^ 3 := by have := NeZero.pos L; positivity
  have hPP : 0 ≤ C / c := by positivity
  have hBc : 0 ≤ 2 * (B / (c / C)) := by positivity
  have hNr : ∀ z, rm.Neutral z → rs.Neutral z := fun z hz => ⟨fun x hx => hz.1 x fun h => hx (hsub h), hz.2⟩
  set β : Torus3D L → ℂ := fun x => ψ x * b (X x) with hβ
  obtain ⟨v₀, hv0, hE0, hfin⟩ := hf.final_det (rs := rs) (ts := ts) (α := T / ts) (η := η) (B := B) hts.le (hM.d_nn hc) hα0 (by linarith)
    hη hη1 hB (fun z hz => hbs z (hNr z hz)) hcmp (β := β) hψ
  -- extension of the minimizer
  have hhom : ∀ (a : ℝ) f, rs.dir ts (fun i => (a : ℂ) * f i) = a ^ 2 * rs.dir ts f := fun a f => by rw [dir_eq, gE_smul]
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_ext hbθ hC (rs.dir ts) hhom (fun z h1 h2 => hbs z ⟨h1, h2⟩) (fun z h1 h2 => hup z ⟨h1, h2⟩) hcov v₀
  obtain ⟨k', hk1', -, hk3'⟩ := exists_ext hbθ hC (rs.dir ts) hhom (fun z h1 h2 => hbs z ⟨h1, h2⟩) (fun z h1 h2 => hup z ⟨h1, h2⟩) hcov v₁
  have hdw : ∀ e, 0 ≤ (T / ts)⁻¹ * dw rs ts e := fun e => mul_nonneg (inv_nonneg.2 hα0.le) (dw_nonneg hts.le (hM.d_nn hc) e)
  have hEn : ∀ v, EnF rs rm ts (T / ts) β v = (T / ts)⁻¹ * rs.dir ts v + ∑ x, ms rm (T / ts) x * ‖β x / rm.p x - v x‖ ^ 2 := fun v => by
    rw [EnF, En, dir_eq]; congr 1
    simp only [gE, Finset.mul_sum, mul_assoc]
  have hKe := Kext_nonneg r hbθ hC
  -- `k` is admissible
  have hdir : rs.dir ts v₀ ≤ T / ts * (2 * B ^ 2 * (L : ℝ) ^ 3) := by
    have h1 : 0 ≤ ∑ x, ms rm (T / ts) x * ‖β x / rm.p x - v₀ x‖ ^ 2 := Finset.sum_nonneg fun x _ =>
      mul_nonneg (by unfold ms; have : 0 ≤ 1 - T / ts := by linarith
                     positivity) (sq_nonneg _)
    have h2 : (T / ts)⁻¹ * rs.dir ts v₀ ≤ 2 * B ^ 2 * (L : ℝ) ^ 3 := by rw [hEn] at hE0; linarith
    rwa [inv_mul_le_iff₀ hα0] at h2
  have hkb : ∀ x, ‖k x‖ ≤ 2 * (B / (c / C)) := fun x => by obtain ⟨y, hy⟩ := hk2 x; rw [hy]; exact hv0 y
  have hkg : ∀ j, avg L (fun x => ‖k (x + projTorus L (bv j)) - k x‖ ^ 2) ≤ Kext r bθ C * (2 * B ^ 2) * (T / ts) := fun j => by
    have h1 : ∑ x, ‖k (x + projTorus L (bv j)) - k x‖ ^ 2 ≤ torusGradNormSq L k := by
      rw [projTorus_bv]
      exact Finset.sum_le_sum fun x _ => Finset.single_le_sum (f := fun j : Fin 3 => ‖k (x + torusBasis L j) - k x‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [avg, inv_mul_le_iff₀ hN]
    calc _ ≤ Kext r bθ C * rs.dir ts v₀ := h1.trans hk3
      _ ≤ Kext r bθ C * (T / ts * (2 * B ^ 2 * (L : ℝ) ^ 3)) := mul_le_mul_of_nonneg_left hdir hKe
      _ = _ := by ring
  have hJ2' := hJ2 k hkb hkg
  -- the functional in sums
  have hJf : ∀ v, (L : ℝ) ^ 3 * Jf L T X F (cM τ md mg) (pM c hf.c0 mA md) b ψ v =
      (L : ℝ) ^ 3 * GF' T X F (cM τ md mg) v + ∑ x, ‖β x - rs.p x * v x‖ ^ 2 := fun v => by
    rw [Jf, mul_add, MarkRec.avg_mul_vol (fun x => ‖ψ x * b (X x) - (pM c hf.c0 mA md (X x) : ℂ) * v x‖ ^ 2)]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [hM.pM_eq hc]
  have hGk : GF' T X F (cM τ md mg) k ≤ GF' T X F (cM τ md mg) v₀ := by
    have h1 := hM.GF_eq hc hτ hT (ts := ts) F k
    have h2 := hM.GF_eq hc hτ hT (ts := ts) F v₀
    have h3 : ∀ x l, bond rs ts T k x l = bond rs ts T v₀ x l := fun x l => by
      by_cases hx : x ∈ rs.D
      · by_cases hl : l ∈ rs.D
        · rw [bond, bond, hk1 x hx, hk1 l hl]
        · rw [bond, bond, (hM.supp l hl).2]; simp
      · rw [bond, bond, (hM.supp x hx).2]; simp
    simp only [h3] at h1
    have h4 := h1.trans h2.symm
    have h5 : 0 < (ts / τ) ^ 2 * (L : ℝ) ^ 3 := by positivity
    have h6 : (ts / τ) ^ 2 * (L : ℝ) ^ 3 * GF' T X F (cM τ md mg) k = (ts / τ) ^ 2 * (L : ℝ) ^ 3 * GF' T X F (cM τ md mg) v₀ := by linarith
    exact (mul_left_cancel₀ h5.ne' h6).le
  have hG0 : ∀ v, 0 ≤ GF' T X F (cM τ md mg) v := fun v => Finset.sum_nonneg fun u _ => avg_nonneg fun x => sq_nonneg _
  -- mass terms
  set Rv := A₁ + 2 * (B / (c / C)) with hRv
  set Dm := Kmass (C / c) Rv B * (s₀ + rem rs rm) with hDm
  have hrsp : ∀ x, 0 ≤ rs.p x ∧ rs.p x ≤ C / c := fun x => by
    by_cases hx : x ∈ rs.D
    · obtain ⟨h1, h2, h3, h4⟩ := hM.bounds x hx
      exact ⟨div_nonneg (hc.le.trans h3) (hc.le.trans h1), div_le_div₀ hC.le h4 hc h1⟩
    · rw [StageRec.p, (hM.supp x hx).2, zero_div]; exact ⟨le_rfl, hPP⟩
  have hrmp : ∀ x, 0 ≤ rm.p x ∧ rm.p x ≤ C / c := fun x => by
    by_cases hx : x ∈ rm.D
    · exact ⟨hf.p_nonneg x, (hf.p_bounds hx).2⟩
    · rw [hf.p_zero hx]; exact ⟨le_rfl, hPP⟩
  have hK0 : 0 ≤ Rv * (2 * B + 2 * (C / c) * Rv) := by positivity
  have hsumD : ∑ x, |rs.p x - rm.p x| * (Rv * (2 * B + 2 * (C / c) * Rv)) ≤ (L : ℝ) ^ 3 * Dm := by
    rw [← MarkRec.avg_mul_vol (fun x => |rs.p x - rm.p x| * (Rv * (2 * B + 2 * (C / c) * Rv)))]
    refine mul_le_mul_of_nonneg_left ?_ hN.le
    refine (avg_mono fun x => mul_le_mul_of_nonneg_right (hp x) hK0).trans (le_of_eq ?_)
    have e : (fun x => C / c * (s₀ + if x ∈ rs.D ∧ x ∉ rm.D then 1 else 0) * (Rv * (2 * B + 2 * (C / c) * Rv))) =
        fun x => Kmass (C / c) Rv B * (s₀ + if x ∈ rs.D ∧ x ∉ rm.D then 1 else 0) := by funext x; rw [Kmass]; ring
    rw [e, avg_smul, avg_add, avg_const]; rfl
  have hmass1 : ∑ x, ‖β x - rm.p x * v₁ x‖ ^ 2 ≤ ∑ x, ‖β x - rs.p x * v₁ x‖ ^ 2 + (L : ℝ) ^ 3 * Dm := by
    refine le_trans ?_ (add_le_add_right hsumD _)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_sub_comm]
    exact mass_diff (hψ x) ((hv₁ x).trans (by rw [hRv]; linarith)) (hrmp x).1 (hrmp x).2 (hrsp x).1 (hrsp x).2
  have hmass2 : ∑ x, ‖β x - rs.p x * k x‖ ^ 2 ≤ ∑ x, ‖β x - rm.p x * v₀ x‖ ^ 2 + (L : ℝ) ^ 3 * Dm := by
    refine le_trans ?_ (add_le_add_right hsumD _)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : (rm.p x : ℂ) * v₀ x = rm.p x * k x := by
      by_cases hx : x ∈ rm.D
      · rw [hk1 x (hsub hx)]
      · rw [hf.p_zero hx]; simp
    rw [h1]
    exact mass_diff (hψ x) ((hkb x).trans (by rw [hRv]; linarith)) (hrsp x).1 (hrsp x).2 (hrmp x).1 (hrmp x).2
  set Off := ∑ x, if x ∈ rm.D then 0 else ‖β x‖ ^ 2 with hOff
  have hOff0 : 0 ≤ Off := Finset.sum_nonneg fun x _ => by positivity
  have hOffv : ∀ v : Torus3D L → ℂ, Off ≤ ∑ x, ‖β x - rm.p x * v x‖ ^ 2 := fun v => Finset.sum_le_sum fun x _ => by
    by_cases hx : x ∈ rm.D
    · rw [ite_eq_left hx]; positivity
    · rw [ite_eq_right hx, hf.p_zero hx]; simp
  have hgap : EnF rs rm ts (T / ts) β v₁ - EnF rs rm ts (T / ts) β v₀ ≤ (L : ℝ) ^ 3 * (4 * ε₀ * B ^ 2 + 3 * (ε₀ + Dm)) := by
    rw [hEn, hEn, ms_sum hf (by linarith), ms_sum hf (by linarith)]
    have hu := hM.grad_upper hc hC hτ hts hT hb hF hk1' hk3'
    have hdn : 0 ≤ (T / ts)⁻¹ * rs.dir ts v₁ := by
      rw [dir_eq]; exact mul_nonneg (inv_nonneg.2 hα0.le) (gE_nonneg (dw_nonneg hts.le (hM.d_nn hc)) _)
    refine resp_alg hN.le hε hε1 hα0.le hα hρ1 hρ0 (hG0 v₁) (hG0 v₀)
      ((mul_le_mul_of_nonneg_right (by linarith) hdn).trans hu) (hM.grad_lower hc hτ hts hT F v₀) (hOffv v₁) (hOffv v₀) hOff0 hmass1 hmass2 ?_ ?_ ?_ hJB
    · rw [hDm, Kmass]; have := rem_nonneg rs rm; positivity
    · rw [← hJf]; exact mul_le_mul_of_nonneg_left hJ1 hN.le
    · have h1 := mul_le_mul_of_nonneg_left hJ2' hN.le
      rw [hJf] at h1
      exact h1.trans (by have := mul_le_mul_of_nonneg_left hGk hN.le; linarith)
  have hKf : 0 ≤ Kfin c C c B := by unfold Kfin; positivity
  rw [avg, inv_mul_le_iff₀ hN]
  refine (hfin v₁).trans ?_
  calc _ ≤ Kfin c C c B * ((η + T / ts + e₁) * (L : ℝ) ^ 3 + (L : ℝ) ^ 3 * (4 * ε₀ * B ^ 2 + 3 * (ε₀ + Dm))) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hgap _) hKf
    _ = _ := by ring

end

end

end Anderson3D.Diffu
