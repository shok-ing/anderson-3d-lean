import Anderson3D.GapCLegal
import Anderson3D.ReplayDAG

/-!
# Stage buffers from one interpolation (`Bf`, `BfMid`, spliced sweep buffers)

Every field of the family is `lin (stage-0 value) (P value) (f k)` with a fraction `f k ∈ (0, 1]`
that increases with the stage. All families used by the two-level run
`Bf s → sweep → BfMid (s+1) → commit → Bf (s+1)` come from the single half-step profile
`frac τ ρ n = 1 - (1 - τ) / 2 (1 + ρ ^ n)`:

* `Bf k`    at half-step `2 k`,
* `BfMid k` at half-step `2 k - 1`,
* `BfSplice s`: `Bf` with the level `s + 1` replaced by `BfMid (s + 1)` (buffers of the sweep of a
  clearing stage, for `GapALegal.legal_reset_family`).

The room between half-steps `n` and `n + 1` is `(1 - τ) / 2 (1 - ρ) ρ ^ n` times the stage-0 gap.
The profile stays below `(1 + τ) / 2 < 1` (`Par.frac_le_theta`): a fixed slack inside the constants of
`P` remains at every stage (needed by the entry coordinates of the tiles, `GapALegal.CoordMargin`).
The start fraction `τ > 0` leaves room between the exact stage-0 bounds and `Bf 0`
(needed for `0 < M_aux 0` and for the coordinate moves of size `O(λ)` that occur at EVERY stage).
-/

namespace Anderson3D.Buf0

open Anderson3D Anderson3D.StageState Anderson3D.GapALegal Anderson3D.GapCLegal
open Anderson3D.Stage0Discharge AndersonTools

noncomputable section

/-! ## 1. Interpolation -/

/-- `x₀ + θ (x₁ - x₀)`. -/
def lin (x₀ x₁ θ : ℝ) : ℝ := x₀ + θ * (x₁ - x₀)

lemma lin_sub (x₀ x₁ θ θ' : ℝ) : lin x₀ x₁ θ' - lin x₀ x₁ θ = (θ' - θ) * (x₁ - x₀) := by
  unfold lin; ring

lemma lin_sub_down (x₀ x₁ θ θ' : ℝ) : lin x₀ x₁ θ - lin x₀ x₁ θ' = (θ' - θ) * (x₀ - x₁) := by
  unfold lin; ring

lemma lin_mono_up {x₀ x₁ θ θ' : ℝ} (hx : x₀ ≤ x₁) (h : θ ≤ θ') : lin x₀ x₁ θ ≤ lin x₀ x₁ θ' := by
  have := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hx)
  linarith [lin_sub x₀ x₁ θ θ']

lemma lin_mono_down {x₀ x₁ θ θ' : ℝ} (hx : x₁ ≤ x₀) (h : θ ≤ θ') : lin x₀ x₁ θ' ≤ lin x₀ x₁ θ := by
  have := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hx)
  linarith [lin_sub_down x₀ x₁ θ θ']

@[simp] lemma lin_zero (x₀ x₁ : ℝ) : lin x₀ x₁ 0 = x₀ := by unfold lin; ring

@[simp] lemma lin_one (x₀ x₁ : ℝ) : lin x₀ x₁ 1 = x₁ := by unfold lin; ring

lemma le_lin_up {x₀ x₁ θ : ℝ} (hx : x₀ ≤ x₁) (h : 0 ≤ θ) : x₀ ≤ lin x₀ x₁ θ := by
  simpa using lin_mono_up hx h

lemma lin_le_up {x₀ x₁ θ : ℝ} (hx : x₀ ≤ x₁) (h : θ ≤ 1) : lin x₀ x₁ θ ≤ x₁ := by
  simpa using lin_mono_up hx h

lemma lin_le_down {x₀ x₁ θ : ℝ} (hx : x₁ ≤ x₀) (h : 0 ≤ θ) : lin x₀ x₁ θ ≤ x₀ := by
  simpa using lin_mono_down hx h

lemma le_lin_down {x₀ x₁ θ : ℝ} (hx : x₁ ≤ x₀) (h : θ ≤ 1) : x₁ ≤ lin x₀ x₁ θ := by
  simpa using lin_mono_down hx h

/-- Stage profile: a monotone fraction in `(0, 1]`. -/
structure Profile where
  f : ℕ → ℝ
  pos : ∀ k, 0 < f k
  le_one : ∀ k, f k ≤ 1
  mono : ∀ k, f k ≤ f (k + 1)

/-- The half-step profile `1 - (1 - τ) / 2 * (1 + ρ ^ n)`: it starts at `τ` and tends to
`(1 + τ) / 2 < 1`, so a fixed slack remains at every stage. -/
def frac (τ ρ : ℝ) (n : ℕ) : ℝ := 1 - (1 - τ) / 2 * (1 + ρ ^ n)

lemma frac_sub (τ ρ : ℝ) (n : ℕ) :
    frac τ ρ (n + 1) - frac τ ρ n = (1 - τ) / 2 * (1 - ρ) * ρ ^ n := by
  unfold frac; rw [pow_succ]; ring

@[simp] lemma frac_zero (τ ρ : ℝ) : frac τ ρ 0 = τ := by unfold frac; rw [pow_zero]; ring

/-- Admissible interpolation parameters. -/
structure Par where
  τ : ℝ
  ρ : ℝ
  hτ0 : 0 < τ
  hτ1 : τ < 1
  hρ0 : 0 < ρ
  hρ1 : ρ < 1

namespace Par

lemma frac_mono (π : Par) : Monotone (frac π.τ π.ρ) := monotone_nat_of_le_succ fun n => by
  have h := mul_nonneg (mul_nonneg (half_pos (sub_pos.2 π.hτ1)).le (sub_nonneg.2 π.hρ1.le))
    (pow_nonneg π.hρ0.le n)
  linarith [frac_sub π.τ π.ρ n]

lemma frac_ge (π : Par) (n : ℕ) : π.τ ≤ frac π.τ π.ρ n := by
  simpa using π.frac_mono (Nat.zero_le n)

/-- **Every level of the profile is at most `(1 + τ) / 2`.** -/
lemma frac_le_theta (π : Par) (n : ℕ) : frac π.τ π.ρ n ≤ (1 + π.τ) / 2 := by
  have h := mul_nonneg (half_pos (sub_pos.2 π.hτ1)).le (pow_nonneg π.hρ0.le n)
  unfold frac; linarith

lemma frac_le_one (π : Par) (n : ℕ) : frac π.τ π.ρ n ≤ 1 :=
  (π.frac_le_theta n).trans (by linarith [π.hτ1])

/-- Profile read off the half-step profile along a monotone index. -/
def profile (π : Par) (idx : ℕ → ℕ) (hidx : ∀ k, idx k ≤ idx (k + 1)) : Profile where
  f k := frac π.τ π.ρ (idx k)
  pos _ := lt_of_lt_of_le π.hτ0 (π.frac_ge _)
  le_one _ := π.frac_le_one _
  mono k := π.frac_mono (hidx k)

/-- Half-step index of the spliced family. -/
def spliceIdx (s k : ℕ) : ℕ := if k = s + 1 then 2 * s + 1 else 2 * k

lemma spliceIdx_mono (s k : ℕ) : spliceIdx s k ≤ spliceIdx s (k + 1) := by
  unfold spliceIdx; split_ifs <;> omega

/-- Profile of `Bf`. -/
def main (π : Par) : Profile := π.profile (fun k => 2 * k) (fun k => by omega)

/-- Profile of `BfMid`. -/
def mid (π : Par) : Profile := π.profile (fun k => 2 * k - 1) (fun k => by omega)

/-- Profile of the spliced family of stage `s`. -/
def splice (π : Par) (s : ℕ) : Profile := π.profile (spliceIdx s) (spliceIdx_mono s)

lemma mid_le_main (π : Par) (k : ℕ) : π.mid.f k ≤ π.main.f k :=
  π.frac_mono (show 2 * k - 1 ≤ 2 * k by omega)

lemma main_le_mid_succ (π : Par) (s : ℕ) : π.main.f s ≤ π.mid.f (s + 1) :=
  π.frac_mono (show 2 * s ≤ 2 * (s + 1) - 1 by omega)

lemma splice_of_ne (π : Par) {s k : ℕ} (h : k ≠ s + 1) : (π.splice s).f k = π.main.f k := by
  change frac _ _ (spliceIdx s k) = frac _ _ (2 * k); rw [spliceIdx, ite_eq_right h]

lemma splice_succ (π : Par) (s : ℕ) : (π.splice s).f (s + 1) = π.mid.f (s + 1) := by
  change frac _ _ (spliceIdx s (s + 1)) = frac _ _ (2 * (s + 1) - 1)
  rw [spliceIdx, ite_eq_left rfl]; congr 1

/-- Sweep room: from `Bf s` to `BfMid (s+1)`. -/
lemma mid_succ_sub_main (π : Par) (s : ℕ) :
    π.mid.f (s + 1) - π.main.f s = (1 - π.τ) / 2 * (1 - π.ρ) * π.ρ ^ (2 * s) :=
  frac_sub π.τ π.ρ (2 * s)

/-- Commit room: from `BfMid (s+1)` to `Bf (s+1)`. -/
lemma main_succ_sub_mid (π : Par) (s : ℕ) :
    π.main.f (s + 1) - π.mid.f (s + 1) = (1 - π.τ) / 2 * (1 - π.ρ) * π.ρ ^ (2 * s + 1) :=
  frac_sub π.τ π.ρ (2 * s + 1)

/-- Room of a non-clearing stage: from `Bf s` to `Bf (s+1)`. -/
lemma main_succ_sub_main (π : Par) (s : ℕ) :
    π.main.f (s + 1) - π.main.f s = (1 - π.τ) / 2 * (1 - π.ρ) * (1 + π.ρ) * π.ρ ^ (2 * s) := by
  have h1 := π.mid_succ_sub_main s; have h2 := π.main_succ_sub_mid s
  rw [pow_succ] at h2; linear_combination h1 + h2

end Par

/-! ## 2. Stage-0 values and the buffer family of a profile -/

/-- The inclusion hypotheses of `mkStage0StartData`: the exact stage-0 constants lie inside `P`. -/
structure Incl (P : ScaleParams) : Prop where
  hcr : P.c_r ≤ stage0mR (bandDelta P.u P.v)
  hCr : 2 * stage0MR ≤ P.C_r
  hcA : P.c_A ≤ 999 / 1000
  hCA : 1001 / 1000 ≤ P.C_A
  hcκ : P.c_κ ≤ stage0mR (bandDelta P.u P.v) / (4 * stage0MR ^ 2)
  hCκ : (stage0mR (bandDelta P.u P.v))⁻¹ ≤ P.C_κ
  hρ : 9 / 10 ≤ P.ρ_shift
  hCsp : stage0Csp ≤ P.C_sp
  hcbroad : P.c_broad ≤ stage0CbroadLo (bandDelta P.u P.v)
  hCbroad : stage0CbroadHi (bandDelta P.u P.v) ≤ P.C_broad
  hCsharp : stage0Csharp (bandDelta P.u P.v) ≤ P.C_sharp

/-- The stage-buffer family of a profile: each constant interpolates between the exact stage-0
value and the fixed constant of `P`. -/
def bufOf (P : ScaleParams) (H : HorizonConfig P) (I : Incl P) (p : Profile) : StageBuffers P H where
  c_r k := lin (stage0mR (bandDelta P.u P.v)) P.c_r (p.f k)
  C_r k := lin (2 * stage0MR) P.C_r (p.f k)
  c_A k := lin (999 / 1000) P.c_A (p.f k)
  C_A k := lin (1001 / 1000) P.C_A (p.f k)
  A1 k := lin (1 / 1000) (1 / 3) (p.f k)
  M_aux k := lin 0 P.M_aux (p.f k)
  c_κ k := lin (stage0mR (bandDelta P.u P.v) / (4 * stage0MR ^ 2)) P.c_κ (p.f k)
  C_κ k := lin (stage0mR (bandDelta P.u P.v))⁻¹ P.C_κ (p.f k)
  C_sp k := lin stage0Csp P.C_sp (p.f k)
  c_broad k := lin (stage0CbroadLo (bandDelta P.u P.v)) P.c_broad (p.f k)
  C_broad k := lin (stage0CbroadHi (bandDelta P.u P.v)) P.C_broad (p.f k)
  hc_r k := le_lin_down I.hcr (p.le_one k)
  hC_r k := lin_le_up I.hCr (p.le_one k)
  hc_A k := le_lin_down I.hcA (p.le_one k)
  hC_A k := lin_le_up I.hCA (p.le_one k)
  hA1 k := lin_le_up (by norm_num) (p.le_one k)
  hM_aux k := lin_le_up P.hMaux_pos.le (p.le_one k)
  hc_κ k := le_lin_down I.hcκ (p.le_one k)
  hC_κ k := lin_le_up I.hCκ (p.le_one k)
  hC_sp k := lin_le_up I.hCsp (p.le_one k)
  hc_broad k := le_lin_down I.hcbroad (p.le_one k)
  hC_broad k := lin_le_up I.hCbroad (p.le_one k)
  mono_c_r k := lin_mono_down I.hcr (p.mono k)
  mono_C_r k := lin_mono_up I.hCr (p.mono k)
  mono_c_A k := lin_mono_down I.hcA (p.mono k)
  mono_C_A k := lin_mono_up I.hCA (p.mono k)
  mono_A1 k := lin_mono_up (by norm_num) (p.mono k)
  mono_M_aux k := lin_mono_up P.hMaux_pos.le (p.mono k)
  mono_c_κ k := lin_mono_down I.hcκ (p.mono k)
  mono_C_κ k := lin_mono_up I.hCκ (p.mono k)
  mono_C_sp k := lin_mono_up I.hCsp (p.mono k)
  mono_c_broad k := lin_mono_down I.hcbroad (p.mono k)
  mono_C_broad k := lin_mono_up I.hCbroad (p.mono k)

section Family

variable {P : ScaleParams} {H : HorizonConfig P} (I : Incl P)

/-- **Ordering facts** for every profile family. -/
theorem bufOf_ord (p : Profile) : StageBuffersOrd (bufOf P H I p) where
  r_le k := by
    have hm := stage0mR_le_one (bandDelta P.u P.v)
    have h1 : (bufOf P H I p).c_r k ≤ stage0mR (bandDelta P.u P.v) := lin_le_down I.hcr (p.pos k).le
    have h2 : 2 * stage0MR ≤ (bufOf P H I p).C_r k := le_lin_up I.hCr (p.pos k).le
    have h3 : (1 : ℝ) ≤ 2 * stage0MR := by unfold stage0MR; norm_num
    linarith
  κ_le k := by
    have hm0 := stage0mR_pos (bandDelta_pos P.hu_gt P.hv_lt)
    have hm1 := stage0mR_le_one (bandDelta P.u P.v)
    have h1 : (bufOf P H I p).c_κ k ≤ stage0mR (bandDelta P.u P.v) / (4 * stage0MR ^ 2) :=
      lin_le_down I.hcκ (p.pos k).le
    have h2 : (stage0mR (bandDelta P.u P.v))⁻¹ ≤ (bufOf P H I p).C_κ k :=
      le_lin_up I.hCκ (p.pos k).le
    have h3 : (1 : ℝ) ≤ (stage0mR (bandDelta P.u P.v))⁻¹ := (one_le_inv₀ hm0).2 hm1
    have h4 : stage0mR (bandDelta P.u P.v) / (4 * stage0MR ^ 2) ≤ 1 := by
      rw [div_le_one (by unfold stage0MR; norm_num)]; unfold stage0MR; linarith
    linarith
  A_le k := by
    have h1 : (bufOf P H I p).c_A k ≤ 999 / 1000 := lin_le_down I.hcA (p.pos k).le
    have h2 : 1001 / 1000 ≤ (bufOf P H I p).C_A k := le_lin_up I.hCA (p.pos k).le
    linarith
  M_aux_pos k := by
    have h : (bufOf P H I p).M_aux k = p.f k * P.M_aux := by
      change lin 0 P.M_aux (p.f k) = _; unfold lin; ring
    rw [h]; exact mul_pos (p.pos k) P.hMaux_pos
  C_sp_ge1 k := by
    have h1 : stage0Csp ≤ (bufOf P H I p).C_sp k := le_lin_up I.hCsp (p.pos k).le
    have h2 : (1 : ℝ) ≤ stage0Csp := by unfold stage0Csp stage0Cdec; norm_num
    linarith
  broad_le k := by
    have h1 : (bufOf P H I p).c_broad k ≤ stage0CbroadLo (bandDelta P.u P.v) :=
      lin_le_down I.hcbroad (p.pos k).le
    have h2 : stage0CbroadHi (bandDelta P.u P.v) ≤ (bufOf P H I p).C_broad k :=
      le_lin_up I.hCbroad (p.pos k).le
    linarith [stage0Cbroad_le (bandDelta_pos P.hu_gt P.hv_lt)]

/-- Nesting at a stage follows from the order of the fractions. -/
theorem bufOf_nested {p p' : Profile} {k : ℕ} (h : p.f k ≤ p'.f k) :
    BufNested (bufOf P H I p) (bufOf P H I p') k where
  c_r := lin_mono_down I.hcr h
  C_r := lin_mono_up I.hCr h
  c_A := lin_mono_down I.hcA h
  C_A := lin_mono_up I.hCA h
  A1 := lin_mono_up (by norm_num) h
  M_aux := lin_mono_up P.hMaux_pos.le h
  c_κ := lin_mono_down I.hcκ h
  C_κ := lin_mono_up I.hCκ h
  C_sp := lin_mono_up I.hCsp h
  c_broad := lin_mono_down I.hcbroad h
  C_broad := lin_mono_up I.hCbroad h

end Family

/-- `BufferedLegal` passes to a wider family at the same stage. -/
theorem bufferedLegal_of_nested {P : ScaleParams} {H : HorizonConfig P} {Bi Bo : StageBuffers P H}
    {k : ℕ} (hN : BufNested Bi Bo k) {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (hb : BufferedLegal P H Bi k η st) : BufferedLegal P H Bo k η st where
  stage_eq := hb.stage_eq
  legal := hb.legal
  r_buf i hi := by
    obtain ⟨h1, h2, h3⟩ := hb.r_buf i hi
    exact ⟨hN.c_r.trans h1, h2.trans hN.C_r, h3.trans hN.C_r⟩
  A_buf i hi := by
    obtain ⟨h1, h2, h3⟩ := hb.A_buf i hi
    exact ⟨hN.c_A.trans h1, h2.trans hN.C_A, h3.trans hN.A1⟩
  a_buf i hi := (hb.a_buf i hi).trans hN.M_aux
  kappa_buf i hi hc := by
    obtain ⟨h1, h2, h3⟩ := hb.kappa_buf i hi hc
    exact ⟨hN.c_κ.trans h1, h2.trans hN.C_κ, h3.trans hN.C_κ⟩
  spatial_buf i hi j hj hij := (hb.spatial_buf i hi j hj hij).trans
    (mul_le_mul_of_nonneg_right hN.C_sp (Real.rpow_nonneg (by positivity) _))
  broad_buf z hz := by
    obtain ⟨h1, h2⟩ := hb.broad_buf z hz
    have hw := broad_weight_nonneg st (by rw [hb.legal.t0_eq]; exact (H.clock_pos 0).le)
      (by rw [hb.legal.t_eq]; exact (H.clock_pos _).le) z
    exact ⟨(mul_le_mul_of_nonneg_right hN.c_broad hw).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right hN.C_broad hw)⟩

/-! ## 3. The three families of the two-level run -/

section Families

variable (P : ScaleParams) (H : HorizonConfig P) (I : Incl P) (π : Par)

/-- Stage-boundary buffers. -/
def Bf : StageBuffers P H := bufOf P H I π.main

/-- Buffers between the sweep (first reset) and the commit (second reset). -/
def BfMid : StageBuffers P H := bufOf P H I π.mid

/-- `Bf` with level `s + 1` replaced by `BfMid (s + 1)`. -/
def BfSplice (s : ℕ) : StageBuffers P H := bufOf P H I (π.splice s)

theorem Bf_ord : StageBuffersOrd (Bf P H I π) := bufOf_ord I _
theorem BfMid_ord : StageBuffersOrd (BfMid P H I π) := bufOf_ord I _
theorem BfSplice_ord (s : ℕ) : StageBuffersOrd (BfSplice P H I π s) := bufOf_ord I _

/-- `BfMid k` is nested in `Bf k` (commit side). -/
theorem BfMid_nested_Bf (k : ℕ) : BufNested (BfMid P H I π) (Bf P H I π) k :=
  bufOf_nested I (π.mid_le_main k)

variable {P H I π}

/-- `Bf s`-legality is legality for the spliced family at stage `s` (sweep input). -/
theorem splice_input {s : ℕ} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (h : BufferedLegal P H (Bf P H I π) s η st) : BufferedLegal P H (BfSplice P H I π s) s η st :=
  bufferedLegal_of_nested (bufOf_nested I (π.splice_of_ne (by omega)).ge) h

/-- Spliced legality at `s + 1` is `BfMid (s + 1)`-legality (sweep output). -/
theorem splice_output {s : ℕ} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (h : BufferedLegal P H (BfSplice P H I π s) (s + 1) η st) :
    BufferedLegal P H (BfMid P H I π) (s + 1) η st :=
  bufferedLegal_of_nested (bufOf_nested I (π.splice_succ s).le) h

end Families

end

end Anderson3D.Buf0
