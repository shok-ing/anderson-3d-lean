import Anderson3D.GapAExec2Stage

/-!
# The site factor `A` at the sweep end

`PreResetCore.hA_pre` needs `‖A_i - 1‖` within the stage-`s` buffer at the sweep end. `SweepOutcome`
records only `ℓ ∈ [c_ell, C_ell]` for a site converted in this stage; here the bound `|ℓ - 1| ≤ 3 R λ`
is read off the exact record `sweepEnd_site`.
-/

namespace Anderson3D.GapAJoin

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open Anderson3D.GapALegal Anderson3D.Buf0
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- `‖A - 1‖ ≤ 3 R λ` for a coupled factor with `|a| ≤ λ`, `‖r‖ ≤ R`, at any clock. -/
lemma coupled_factor_close (H : HorizonConfig P) {R a : ℝ} {r : ℂ} (hR : 1 ≤ R)
    (hsm : R * H.lam ≤ 1 / 8) (k : ℕ) (ha : |a| ≤ H.lam) (hr : ‖r‖ ≤ R) :
    ‖Replay.A_coupled a (H.clock k) r - 1‖ ≤ 3 * (R * H.lam) := by
  have hl := lam_nonneg' H
  have hR0 : 0 ≤ R := by linarith
  have hrn := norm_nonneg r
  refine (norm_A_coupled_sub_one_le a (H.clock k) r (H.clock_pos k).le).trans ?_
  have h1 : |a| * ‖r‖ ≤ H.lam * R := mul_le_mul ha hr hrn hl
  have h2 : H.clock k * ‖r‖ ^ 2 ≤ H.lam ^ 2 * R ^ 2 :=
    mul_le_mul (clock_le_lam_sq H k) (pow_le_pow_left₀ hrn hr 2) (by positivity) (by positivity)
  have h3 : (R * H.lam) ^ 2 ≤ R * H.lam := by
    have : 0 ≤ R * H.lam := mul_nonneg hR0 hl
    nlinarith
  nlinarith

/-- `‖A - 1‖ ≤ 1/1000` gives the three bounds with the tightest buffers. -/
lemma factor_bounds {A : ℂ} (h : ‖A - 1‖ ≤ 1 / 1000) :
    999 / 1000 ≤ ‖A‖ ∧ ‖A‖ ≤ 1001 / 1000 := by
  have h1 := norm_sub_norm_le (1 : ℂ) (1 - A)
  have h2 := norm_add_le (A - 1) 1
  rw [norm_one, sub_sub_cancel, norm_sub_rev] at h1
  rw [sub_add_cancel, norm_one] at h2
  constructor <;> linarith

/-- Factor `ℓ` of a converted site. -/
lemma preconvert_ell_close {R : ℝ} (hR : 1 ≤ R) (hsm : R * H.lam ≤ 1 / 8) (k : ℕ) (e : SiteData)
    (hk : e.kind = .coupled) (hr : ‖e.rStored‖ ≤ R) (ha : |e.a| ≤ H.lam) :
    |(preconvertSite (H.clock k) e).ℓ - 1| ≤ 3 * (R * H.lam) := by
  have h1 : (preconvertSite (H.clock k) e).ℓ = ‖Replay.A_coupled e.a (H.clock k) e.rStored‖ := by
    simp only [preconvertSite, hk, ↓reduceIte]
  have h2 := abs_norm_sub_norm_le (Replay.A_coupled e.a (H.clock k) e.rStored) 1
  rw [norm_one] at h2
  rw [h1]
  exact h2.trans (coupled_factor_close H hR hsm k ha hr)

/-- **`PreResetCore.hA_pre` at the real sweep end**, with the stage-`s` buffers. `hcoup` is the last
conclusion of `Buf0.sweep_r_and_core` with its `r` box. -/
theorem A_buf_sweepEndM {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s} {ω : Ω}
    {d : ∀ k, TileDecision sch k} {st0 : GlobalStageState H.L} {τ τ' η η' : Torus3D H.L → Bool}
    {Bf : StageBuffers P H} (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (hC : TrialsCommitted sch ω d st0) (hS : SweepSmall P H)
    (hsm : 3 * ((P.C_r + 1) * H.lam) ≤ 1 / 1000) (hb : BufferedLegal P H Bf s η' st0)
    (hlo : Bf.c_A s ≤ 999 / 1000) (hhi : 1001 / 1000 ≤ Bf.C_A s) (h1 : 1 / 1000 ≤ Bf.A1 s)
    (hr : ∀ i ∈ (sweepEndM sch ω d st0).activeSet,
      ‖((sweepEndM sch ω d st0).site i).rExact‖ ≤ P.C_r)
    (hcoup : ∀ i ∈ (sweepEndM sch ω d st0).activeSet,
      ((sweepEndM sch ω d st0).site i).kind = .coupled →
        |((sweepEndM sch ω d st0).site i).a| ≤ H.lam) :
    ∀ i ∈ (sweepEndM sch ω d st0).activeSet, Bf.c_A s ≤ ‖(sweepEndM sch ω d st0).siteA i‖ ∧
      ‖(sweepEndM sch ω d st0).siteA i‖ ≤ Bf.C_A s ∧
      ‖(sweepEndM sch ω d st0).siteA i - 1‖ ≤ Bf.A1 s := by
  intro i hi
  have hbox := entryBox_of_buffered hS hb
  have hCr : 1 ≤ P.C_r + 1 := hbox.hR
  have key : ‖(sweepEndM sch ω d st0).siteA i - 1‖ ≤ 1 / 1000 →
      Bf.c_A s ≤ ‖(sweepEndM sch ω d st0).siteA i‖ ∧
      ‖(sweepEndM sch ω d st0).siteA i‖ ≤ Bf.C_A s ∧
      ‖(sweepEndM sch ω d st0).siteA i - 1‖ ≤ Bf.A1 s := fun h =>
    ⟨hlo.trans (factor_bounds h).1, (factor_bounds h).2.trans hhi, h.trans h1⟩
  have hk : ((sweepEndM sch ω d st0).site i).kind ≠ .terminal := (Finset.mem_filter.1 hi).2
  by_cases hc : ((sweepEndM sch ω d st0).site i).kind = .coupled
  · refine key (le_trans ?_ hsm)
    have hA : (sweepEndM sch ω d st0).siteA i =
        Replay.A_coupled ((sweepEndM sch ω d st0).site i).a (H.clock (s + 1))
          ((sweepEndM sch ω d st0).site i).rExact := by
      unfold GlobalStageState.siteA
      rw [ite_eq_left hc]; rfl
    rw [hA]
    exact coupled_factor_close H hCr hbox.hsmall _ (hcoup i hi hc) ((hr i hi).trans (by linarith))
  · have hA : (sweepEndM sch ω d st0).siteA i = (((sweepEndM sch ω d st0).site i).ℓ : ℂ) := by
      unfold GlobalStageState.siteA
      rw [ite_eq_right hc]
    obtain ⟨hn, ⟨h2, p, hp⟩ | ⟨ξ, p, hp⟩⟩ := sweepEnd_site hV hT hC i hk
    · exact absurd (by rw [hp]; exact h2) hc
    · have hℓ : ((sweepEndM sch ω d st0).site i).ℓ =
          (preconvertSite (H.clock s) (st0.site i)).ℓ := by rw [hp]; rfl
      by_cases he : (st0.site i).kind = .coupled
      · refine key (le_trans ?_ hsm)
        have h3 := preconvert_ell_close hCr hbox.hsmall s (st0.site i) he (hbox.stored i he)
          (hbox.report i he)
        rw [hA, hℓ, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        exact h3
      · have h3 := hb.A_buf i (mem_active_of_ne hn)
        have h4 : st0.siteA i = ((st0.site i).ℓ : ℂ) := by
          unfold GlobalStageState.siteA
          rw [ite_eq_right he]
        rw [hA, hℓ, preconvertSite_of_ne _ _ he, ← h4]
        exact h3

end

end Anderson3D.GapAJoin
