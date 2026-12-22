import Anderson3D.GapALegalRowEta
import Anderson3D.MasterRepair3Skeleton

/-!
# Part A, O3: the row exports in the objects of the skeleton

`exists_rows_skel`: the field `rows` of `JoinRow` follows from `SoundRow` and `RetryRow`, for constants
with `R₀ = C_r + 1` and `η = etaB a b`, below one clock which depends on the constants only.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.GapA.Exec
open Anderson3D.GapA.Sched Anderson3D.GapAJoin Anderson3D.FullAssemblyRepaired3 Set

noncomputable section

/-- **The row exports of `JoinRow`.** `t₀` depends on the band, `q` and `Cin` only, so it can be put into
the free clock condition `Ex` of `exists_consts3`. -/
theorem exists_rows_skel {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} (q : ℝ) (hq_lo : 3 / 4 < q)
    (hq_lt1 : q < 1) {CH Cin : ℝ} (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin) (hsp : 2 * stage0Csp ≤ Cin) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ k : Consts3 ha hab hb, k.q = q → k.CH = CH → k.Cin = Cin → k.R₀ = CrB + 1 →
      k.η = etaB a b → ∀ (z : Hz k) (T : StoredData z.I), z.H.clock 0 ≤ t₀ → SoundRow z T →
      RetryRow z T → ∀ ω (s : Fin z.H.m) st_in prevCuts, Buf3 z T s ω st_in prevCuts →
      ∀ E ∈ Ioo z.P.u z.P.v, E ∉ (execCutsM (Ex3 z T) ω s st_in prevCuts : Set ℝ) →
      ∃ (K : RowConst) (R : RunConst) (Rd : ℕ) (H_in C_in : ℝ),
        RunInputs ((Ex3 z T).sched s) ω ((Ex3 z T).dec ω s st_in E) (st_in E) K R 4096 Rd H_in C_in ∧
          RowTails K R Rd ∧ K.C_ρ ≤ z.P.C_r + z.P.C_r / z.P.c_A := by
  obtain ⟨t₀, h0, h⟩ := exists_rows_band3 ha hab hb q hq_lo hq_lt1 4096 (by norm_num) hCH hCin hsp
  refine ⟨t₀, h0, ?_⟩
  intro k eq eH ei hR hη z T ht h1 h2 ω s st_in prevCuts hB
  subst eq eH ei
  have hs := (k.num z.σ z.hσ0 z.hσ_lt z.H).2.2.1
  rw [hR, hη] at hs
  exact h k.σ_exec z.σ z.hσ0 z.hσ_lt z.H z.Ic _ _ _ _ _ _ _ _ z.facts hs _ _ _ z.I _ (privFam z.I)
    (RL3 z T) k.Kr _ ω s st_in prevCuts rfl ((GapC.clock_le_zero z.H s).trans ht) hB
    (h1 ω s st_in prevCuts hB) (h2 ω s st_in prevCuts hB)

end

end Anderson3D.GapALegal
