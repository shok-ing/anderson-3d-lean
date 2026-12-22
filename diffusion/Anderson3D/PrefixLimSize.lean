import Anderson3D.PrefixStageBase
import Anderson3D.PrefixClearNums
import Anderson3D.PrefixLimLoc

/-!
# The numbers of the heat boxes along the approach

* `Approach.lam_lim`, `Approach.last_lim` : limits of `λ` and of the last clock.
* `ctxNums_of` : **all numbers of a stage which a heat box reads** converge or are eventually constant along the approach, with
  positive lower bounds for the clock, for the damping and for `λ² - t`. No other steps are excluded than those of `SizesOK`.
* `boxRadii_of`, `coreBound_of` : the radii of the boxes and the bound on the size of a core.
-/

namespace Anderson3D.PrefixStage

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.GapA.Sched Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.Multiscale Anderson3D.VarStep
open Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.HeatExec Anderson3D.PrefixClear
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {D N : ℕ} {β σ t₁ : ℝ}

/-- The passive cap of the heat boxes, a number. -/
def boxA : ℝ :=
  max 1 (max (3 * (2 * stage0Csp / (1 / 2)) + 4 * stage0MR / (1 / 2 * min 1 (1 / 4)) + 2)
    (2 / (1 / 2) + 2 * (4 * stage0MR / (1 / 2 * min 1 (1 / 4))) + 2))

lemma Mem.boxA_eq (x : Mem ha hab hb D N β σ t₁) : heatEntryABound (x.d.p.P ha hab hb) = boxA := rfl

lemma Mem.boxCD_eq (x : Mem ha hab hb D N β σ t₁) : heatEntryCD (x.d.p.P ha hab hb) = crB a b / 2 := rfl

lemma Mem.boxCin_eq (x : Mem ha hab hb D N β σ t₁) : heatEntryCin (x.d.p.P ha hab hb) = heatCin σ := by
  have h : heatEntryCin (x.d.p.P ha hab hb) = heatCin x.z.σ := rfl
  rw [h, x.sigma]

/-- The cap of the heat trees is the same for all members. -/
lemma Mem.B0_eq (x : Mem ha hab hb D N β σ t₁) : x.d.p.B0 = Freedman.BPar := x.unif.fixed.B0_eq

namespace Approach

variable {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} {qs : ℝ} (h : Approach l C qs)
include h

/-- **`λ` converges** to `σ`. -/
theorem lam_lim {κ : ℝ} (hκ : κ ∈ C) : Tendsto (fun x => x.d.H.lam) (l κ) (𝓝 σ) := by
  have h1 := (h.clock hκ 0).sqrt
  rw [pow_zero, mul_one, Real.sqrt_sq h.σ_pos.le] at h1
  refine h1.congr fun x => ?_
  rw [x.clock_eq, x.lam_eq]
  unfold Replay.clockM
  rw [pow_zero, mul_one]

/-- **The last clock tends to zero.** -/
theorem last_lim {κ : ℝ} (hκ : κ ∈ C) : Tendsto (fun x => x.d.H.clock x.d.H.m) (l κ) (𝓝 0) := by
  have h4 := (clock_tendsto σ h.qs_mem (h.q κ hκ) (h.m κ hκ)).1.mul (h.clock hκ 0)
  rw [zero_mul] at h4
  refine h4.congr fun x => ?_
  rw [x.clock_eq, x.clock_eq]
  unfold Replay.clockM
  ring

end Approach

/-- **The numbers of the heat boxes of stage `s` along the approach.** -/
theorem ctxNums_of {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} {qs : ℝ} (h : Approach l C qs) (s : ℕ) :
    CtxNums l C (fun _ x => x.d.H.clock (s + 1)) (fun _ x => x.d.H.lam) (fun _ x => x.d.H.clock x.d.H.m)
      (fun _ x => heatEntryABound (x.d.p.P ha hab hb)) (fun _ x => heatEntryCD (x.d.p.P ha hab hb))
      (fun _ x => heatEntryCin (x.d.p.P ha hab hb)) := by
  have hpos := h.clock_lim_pos (s + 1)
  have hcr := crB_pos ha hab hb
  have hlow : ∀ κ ∈ C, ∀ᶠ x in l κ, σ ^ 2 * qs ^ (s + 1) / 2 ≤ x.d.H.clock (s + 1) := fun κ hκ =>
    (h.clock hκ (s + 1)).eventually_const_le (half_lt_self hpos)
  -- a comparison of a size with an integer
  have hcmp : ∀ (r : Size), r ∈ runSizes a b σ D → ∀ m : ℕ,
      StableOn l C (fun _ x => decide (r.eval x.q (x.d.H.clock (s + 1)) ≤ (m : ℝ))) ∧
      StableOn l C (fun _ x => decide ((m : ℝ) ≤ r.eval x.q (x.d.H.clock (s + 1)))) ∧
      StableOn l C (fun _ x => decide ((m : ℝ) < r.eval x.q (x.d.H.clock (s + 1)))) := fun r hr m => by
    obtain ⟨p₁, p₂, p₃, _, h1⟩ := h.size_cmp (s + 1) hr (m : ℤ)
    refine ⟨stable_of_eq p₂ fun κ hκ => ?_, stable_of_eq p₁ fun κ hκ => ?_, stable_of_eq p₃ fun κ hκ => ?_⟩ <;>
      filter_upwards [h1 κ hκ] with x g1
    · exact_mod_cast g1.2.1
    · exact_mod_cast g1.1
    · exact_mod_cast g1.2.2.1
  have hev : ∀ (p : ℝ) (q t : ℝ), (Size.pow 1 p 0).eval q t = t ^ (-p) := fun p q t => by simp [Size.eval]
  obtain ⟨J, _, hJ⟩ := h.size (s + 1) (r := .log 4 (Real.exp 1)) (by simp [runSizes])
  obtain ⟨_, N', hN⟩ := h.size (s + 1) (r := .pow 1 (1 + Freedman.ehPar) 0) (by simp [runSizes])
  obtain ⟨Mi, _, hMi⟩ := h.size (s + 1) (r := .pow (heatCin σ) 6040 0) (by simp [runSizes])
  obtain ⟨Mc, _, hMc⟩ := h.size (s + 1) (r := .pow 4 80 0) (by simp [runSizes])
  obtain ⟨Rh, _, hR⟩ := h.size (s + 1) (r := .pow 1 Freedman.uPar 0) (by simp [runSizes])
  obtain ⟨p, hp⟩ := h.late (s + 1)
  exact {
    t := .of_tendsto fun κ hκ => h.clock hκ (s + 1)
    t0 := fun κ hκ => ⟨_, half_pos hpos, hlow κ hκ⟩
    cD := fun κ hκ => ⟨crB a b / 2 * (σ ^ 2 * qs ^ (s + 1) / 2), mul_pos (half_pos hcr) (half_pos hpos),
      (hlow κ hκ).mono fun x g => by rw [x.boxCD_eq]; exact mul_le_mul_of_nonneg_left g (half_pos hcr).le⟩
    lam := .of_tendsto fun κ hκ => h.lam_lim hκ
    gap := fun κ hκ => by
      have h1 : 0 < σ ^ 2 - σ ^ 2 * qs ^ (s + 1) := by
        have h2 := pow_lt_one₀ h.qs_mem.1.le h.qs_mem.2 (Nat.succ_ne_zero s)
        have h3 := mul_lt_mul_of_pos_left h2 (pow_pos h.σ_pos 2)
        rw [mul_one] at h3
        exact sub_pos.2 h3
      exact ⟨_, half_pos h1, (((h.lam_lim hκ).pow 2).sub (h.clock hκ (s + 1))).eventually_const_le (half_lt_self h1)⟩
    tf := .of_tendsto fun κ hκ => h.last_lim hκ
    Ab := (TameOn.const boxA).congr fun κ _ => .of_forall fun x => x.boxA_eq.symm
    late := stable_of_eq p fun κ hκ => hp κ hκ
    J := stable_of_eq J fun κ hκ => (hJ κ hκ).mono fun x g => by
      have ht := x.d.H.clock_pos (s + 1)
      rw [← g.1]
      simp only [Size.eval, Replay.logClock]
      rw [Real.log_div (Real.exp_pos 1).ne' ht.ne', Real.log_exp, Real.log_div one_ne_zero ht.ne', Real.log_one, zero_sub,
        sub_eq_add_neg]
    N := stable_of_eq N' fun κ hκ => (hN κ hκ).mono fun x g => by rw [← hev _ x.q, g.2]
    Mi := stable_of_eq Mi fun κ hκ => (hMi κ hκ).mono fun x g => by
      rw [x.boxCin_eq, ← g.1]; simp only [Size.eval, pow_zero, div_one]
    Mc := stable_of_eq Mc fun κ hκ => (hMc κ hκ).mono fun x g => by rw [← g.1]; simp only [Size.eval, pow_zero, div_one]
    hop := stable_of_eq Rh fun κ hκ => (hR κ hκ).mono fun x g => by rw [← hev _ x.q, g.1]
    s4 := fun m => by simpa only [hev] using (hcmp (.pow 1 (4 / 1000) 0) (by simp [runSizes]) m).1
    s5 := fun m => by simpa only [hev] using (hcmp (.pow 1 (5 / 1000) 0) (by simp [runSizes]) m).1
    s9 := fun m => by simpa only [hev] using (hcmp (.pow 1 (1 / 10 ^ 9) 0) (by simp [runSizes]) m).1
    sr := fun m => by
      simpa only [Size.eval, pow_zero, div_one] using (hcmp (.pow 10 Freedman.chiPar 0) (by simp [runSizes]) m).2.1
    sT := fun m => by simpa only [hev] using (hcmp (.pow 1 (1 + Freedman.ehPar) 0) (by simp [runSizes]) m).2.2 }

/-- **The radii of the heat boxes of stage `s` are eventually constant**, the same for all factors: connection of the core, box, near
set, ball of the records which are read. -/
theorem boxRadii_of {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} {qs : ℝ} (h : Approach l C qs) (s : ℕ) :
    ∃ rc ri rn rb : ℕ, ∀ κ ∈ C, ∀ᶠ x in l κ, clearingRConn (x.d.H.clock (s + 1)) = rc ∧ clearingRInner (x.d.H.clock (s + 1)) = ri ∧
      ⌊2 * x.d.H.clock (s + 1) ^ (-4 : ℝ)⌋₊ = rn ∧ ⌊x.d.H.clock (s + 1) ^ (-10 : ℝ)⌋₊ = rb := by
  obtain ⟨_, rc, h1⟩ := h.size (s + 1) (r := .pow 1 8 0) (by simp [runSizes])
  obtain ⟨ri, _, h2⟩ := h.size (s + 1) (r := .pow 8 4 0) (by simp [runSizes])
  obtain ⟨_, rn, h3⟩ := h.size (s + 1) (r := .pow 2 4 0) (by simp [runSizes])
  obtain ⟨_, rb, h4⟩ := h.size (s + 1) (r := .pow 1 10 0) (by simp [runSizes])
  refine ⟨rc, ri, rn, rb, fun κ hκ => ?_⟩
  filter_upwards [h1 κ hκ, h2 κ hκ, h3 κ hκ, h4 κ hκ] with x g1 g2 g3 g4
  refine ⟨by rw [clearingRConn_eq x.q]; exact g1.2, by rw [clearingRInner_eq x.q]; exact g2.1, ?_, ?_⟩
  · rw [← g3.2]; simp only [Size.eval, pow_zero, div_one]
  · rw [← g4.2]; simp only [Size.eval, pow_zero, div_one, one_mul]

/-- **The bound on the size of a core** is decided the same way for all factors. -/
theorem coreBound_of {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} {qs : ℝ} (h : Approach l C qs) (s m : ℕ) :
    ∃ p : Bool, ∀ κ ∈ C, ∀ᶠ x in l κ, decide ((m : ℝ) ≤ x.d.H.clock (s + 1) ^ (-Freedman.nuPar)) = p := by
  obtain ⟨p, _, _, _, h1⟩ := h.size_cmp (s + 1) (r := .pow 1 Freedman.nuPar 0) (by simp [runSizes]) (m : ℤ)
  refine ⟨p, fun κ hκ => (h1 κ hκ).mono fun x g => ?_⟩
  have g1 := g.1
  simp only [Size.eval, pow_zero, div_one, one_mul, Int.cast_natCast] at g1
  exact g1

end

end Anderson3D.PrefixStage
