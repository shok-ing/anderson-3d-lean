import Anderson3D.Buf0Init

/-!
# Per-stage room of the explicit buffers and the disorder condition

* `RoomEq`: the exact increments of all eleven fields between two levels, `x · gap`.
  `room_sweep` (`Bf s → BfMid (s+1)`), `room_commit` (`BfMid (s+1) → Bf (s+1)`),
  `room_noclear` (`Bf s → Bf (s+1)`), `room_splice`.
* `RoomGE B k B' k' ε`: every field has additive room at least `ε`.
* `rooms_of_sigma`: if `q ^ α ≤ ρ ^ 2` and `K (4 σ²) ^ α ≤ (1-τ)/2 (1-ρ) ρ · gapMin P`, then the
  budget `K t_s ^ α` fits in all three rooms at EVERY stage.
* `multiscale_rooms`: for `mkMultiscaleScaleParams`, with an explicit threshold
  `sigmaThresh a b q α K > 0` which depends on neither `σ`, the horizon nor the stage.
-/

namespace Anderson3D.Buf0

open Anderson3D Anderson3D.StageState Anderson3D.GapALegal Anderson3D.GapCLegal
open Anderson3D.Stage0Discharge AndersonTools

noncomputable section

/-! ## 1. Exact increments -/

/-- Exact increments from level `B k` to level `B' k'`: `x` times the stage-0 gap, field by field. -/
structure RoomEq {P : ScaleParams} {H : HorizonConfig P} (B : StageBuffers P H) (k : ℕ)
    (B' : StageBuffers P H) (k' : ℕ) (x : ℝ) : Prop where
  c_r : B.c_r k - B'.c_r k' = x * (stage0mR (bandDelta P.u P.v) - P.c_r)
  C_r : B'.C_r k' - B.C_r k = x * (P.C_r - 2 * stage0MR)
  c_A : B.c_A k - B'.c_A k' = x * (999 / 1000 - P.c_A)
  C_A : B'.C_A k' - B.C_A k = x * (P.C_A - 1001 / 1000)
  A1 : B'.A1 k' - B.A1 k = x * (1 / 3 - 1 / 1000)
  M_aux : B'.M_aux k' - B.M_aux k = x * P.M_aux
  c_κ : B.c_κ k - B'.c_κ k' = x * (stage0mR (bandDelta P.u P.v) / (4 * stage0MR ^ 2) - P.c_κ)
  C_κ : B'.C_κ k' - B.C_κ k = x * (P.C_κ - (stage0mR (bandDelta P.u P.v))⁻¹)
  C_sp : B'.C_sp k' - B.C_sp k = x * (P.C_sp - stage0Csp)
  c_broad : B.c_broad k - B'.c_broad k' = x * (stage0CbroadLo (bandDelta P.u P.v) - P.c_broad)
  C_broad : B'.C_broad k' - B.C_broad k = x * (P.C_broad - stage0CbroadHi (bandDelta P.u P.v))

section Rooms

variable {P : ScaleParams} {H : HorizonConfig P} (I : Incl P)

theorem bufOf_roomEq (p p' : Profile) (k k' : ℕ) :
    RoomEq (bufOf P H I p) k (bufOf P H I p') k' (p'.f k' - p.f k) where
  c_r := lin_sub_down _ _ _ _
  C_r := lin_sub _ _ _ _
  c_A := lin_sub_down _ _ _ _
  C_A := lin_sub _ _ _ _
  A1 := lin_sub _ _ _ _
  M_aux := (lin_sub _ _ _ _).trans (by rw [sub_zero])
  c_κ := lin_sub_down _ _ _ _
  C_κ := lin_sub _ _ _ _
  C_sp := lin_sub _ _ _ _
  c_broad := lin_sub_down _ _ _ _
  C_broad := lin_sub _ _ _ _

variable (H) (π : Par) (s : ℕ)

/-- Room of the sweep and first reset on a clearing stage. -/
theorem room_sweep : RoomEq (Bf P H I π) s (BfMid P H I π) (s + 1)
    ((1 - π.τ) / 2 * (1 - π.ρ) * π.ρ ^ (2 * s)) :=
  π.mid_succ_sub_main s ▸ bufOf_roomEq I π.main π.mid s (s + 1)

/-- Room of the commit and second reset. -/
theorem room_commit : RoomEq (BfMid P H I π) (s + 1) (Bf P H I π) (s + 1)
    ((1 - π.τ) / 2 * (1 - π.ρ) * π.ρ ^ (2 * s + 1)) :=
  π.main_succ_sub_mid s ▸ bufOf_roomEq I π.mid π.main (s + 1) (s + 1)

/-- Room of a non-clearing stage. -/
theorem room_noclear : RoomEq (Bf P H I π) s (Bf P H I π) (s + 1)
    ((1 - π.τ) / 2 * (1 - π.ρ) * (1 + π.ρ) * π.ρ ^ (2 * s)) :=
  π.main_succ_sub_main s ▸ bufOf_roomEq I π.main π.main s (s + 1)

/-- The sweep room inside the spliced family (the shape used by `legal_reset_family`). -/
theorem room_splice : RoomEq (BfSplice P H I π s) s (BfSplice P H I π s) (s + 1)
    ((1 - π.τ) / 2 * (1 - π.ρ) * π.ρ ^ (2 * s)) := by
  have h := bufOf_roomEq (H := H) I (π.splice s) (π.splice s) s (s + 1)
  rwa [π.splice_succ, π.splice_of_ne (by omega : s ≠ s + 1), π.mid_succ_sub_main] at h

end Rooms

/-! ## 2. Uniform additive room -/

/-- Every field of `B' k'` is wider than `B k` by at least `ε`. -/
structure RoomGE {P : ScaleParams} {H : HorizonConfig P} (B : StageBuffers P H) (k : ℕ)
    (B' : StageBuffers P H) (k' : ℕ) (ε : ℝ) : Prop where
  c_r : B'.c_r k' ≤ B.c_r k - ε
  C_r : B.C_r k + ε ≤ B'.C_r k'
  c_A : B'.c_A k' ≤ B.c_A k - ε
  C_A : B.C_A k + ε ≤ B'.C_A k'
  A1 : B.A1 k + ε ≤ B'.A1 k'
  M_aux : B.M_aux k + ε ≤ B'.M_aux k'
  c_κ : B'.c_κ k' ≤ B.c_κ k - ε
  C_κ : B.C_κ k + ε ≤ B'.C_κ k'
  C_sp : B.C_sp k + ε ≤ B'.C_sp k'
  c_broad : B'.c_broad k' ≤ B.c_broad k - ε
  C_broad : B.C_broad k + ε ≤ B'.C_broad k'

theorem RoomGE.mono {P : ScaleParams} {H : HorizonConfig P} {B B' : StageBuffers P H} {k k' : ℕ}
    {ε ε' : ℝ} (h : RoomGE B k B' k' ε) (hε : ε' ≤ ε) : RoomGE B k B' k' ε' where
  c_r := by linarith [h.c_r]
  C_r := by linarith [h.C_r]
  c_A := by linarith [h.c_A]
  C_A := by linarith [h.C_A]
  A1 := by linarith [h.A1]
  M_aux := by linarith [h.M_aux]
  c_κ := by linarith [h.c_κ]
  C_κ := by linarith [h.C_κ]
  C_sp := by linarith [h.C_sp]
  c_broad := by linarith [h.c_broad]
  C_broad := by linarith [h.C_broad]

/-- The smallest stage-0 gap over the eleven fields. -/
def gapMin (P : ScaleParams) : ℝ :=
  min (stage0mR (bandDelta P.u P.v) - P.c_r) <| min (P.C_r - 2 * stage0MR) <|
  min (999 / 1000 - P.c_A) <| min (P.C_A - 1001 / 1000) <| min (1 / 3 - 1 / 1000) <|
  min P.M_aux <| min (stage0mR (bandDelta P.u P.v) / (4 * stage0MR ^ 2) - P.c_κ) <|
  min (P.C_κ - (stage0mR (bandDelta P.u P.v))⁻¹) <| min (P.C_sp - stage0Csp) <|
  min (stage0CbroadLo (bandDelta P.u P.v) - P.c_broad)
    (P.C_broad - stage0CbroadHi (bandDelta P.u P.v))

/-- `ε ≤ x · gapMin` fits in every field when the increments are `x · gap`. -/
theorem RoomEq.toGE {P : ScaleParams} {H : HorizonConfig P} {B B' : StageBuffers P H} {k k' : ℕ}
    {x ε : ℝ} (h : RoomEq B k B' k' x) (hx : 0 ≤ x) (hε : ε ≤ x * gapMin P) :
    RoomGE B k B' k' ε := by
  have key : ∀ g : ℝ, gapMin P ≤ g → ε ≤ x * g := fun g hg =>
    hε.trans (mul_le_mul_of_nonneg_left hg hx)
  have hg := le_refl (gapMin P)
  conv at hg => rhs; unfold gapMin
  simp only [le_min_iff] at hg
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := hg
  exact
  { c_r := by linarith [h.c_r, key _ g1]
    C_r := by linarith [h.C_r, key _ g2]
    c_A := by linarith [h.c_A, key _ g3]
    C_A := by linarith [h.C_A, key _ g4]
    A1 := by linarith [h.A1, key _ g5]
    M_aux := by linarith [h.M_aux, key _ g6]
    c_κ := by linarith [h.c_κ, key _ g7]
    C_κ := by linarith [h.C_κ, key _ g8]
    C_sp := by linarith [h.C_sp, key _ g9]
    c_broad := by linarith [h.c_broad, key _ g10]
    C_broad := by linarith [h.C_broad, key _ g11] }

/-! ## 3. Clock budgets -/

lemma clock_eq {P : ScaleParams} (H : HorizonConfig P) (s : ℕ) :
    H.clock s = P.q ^ s * H.clock 0 := by
  induction s with
  | zero => simp
  | succ n ih => rw [H.clock_succ, ih, pow_succ]; ring

/-- `t₀ = λ²`. -/
lemma clock_zero_eq {P : ScaleParams} (H : HorizonConfig P) : H.clock 0 = H.lam ^ 2 := by
  rw [H.lam_sq]; simp [HorizonConfig.clock, Replay.clockM_zero]

/-- `t₀ = λ² ≤ 4 σ²`. -/
lemma clock_zero_le {P : ScaleParams} (H : HorizonConfig P) : H.clock 0 ≤ 4 * P.σ ^ 2 := by
  have h2 : H.lam ^ 2 ≤ (2 * P.σ) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) H.lam_le_two_sigma 2
  rw [clock_zero_eq]; linarith

/-- Geometric decay of a power budget. -/
theorem budget_decay {P : ScaleParams} (H : HorizonConfig P) {K α ρ R : ℝ} (hK : 0 ≤ K)
    (hα : 0 ≤ α) (hqρ : P.q ^ α ≤ ρ ^ 2) (h0 : K * (4 * P.σ ^ 2) ^ α ≤ R) (s : ℕ) :
    K * H.clock s ^ α ≤ R * ρ ^ (2 * s) := by
  have ht0 := (H.clock_pos 0).le
  have hq0 := P.hq0.le
  have h1 : H.clock s ^ α = (P.q ^ α) ^ s * H.clock 0 ^ α := by
    rw [clock_eq, Real.mul_rpow (pow_nonneg hq0 s) ht0, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hq0, ← Real.rpow_mul hq0, mul_comm (s : ℝ) α]
  have h2 : (P.q ^ α) ^ s ≤ ρ ^ (2 * s) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (Real.rpow_nonneg hq0 _) hqρ s
  have h3 : K * H.clock 0 ^ α ≤ R :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 (clock_zero_le H) hα) hK).trans h0
  have h4 : 0 ≤ K * H.clock 0 ^ α := mul_nonneg hK (Real.rpow_nonneg ht0 _)
  have h5 : 0 ≤ ρ ^ (2 * s) := by rw [pow_mul]; positivity
  calc K * H.clock s ^ α = (P.q ^ α) ^ s * (K * H.clock 0 ^ α) := by rw [h1]; ring
    _ ≤ ρ ^ (2 * s) * R := mul_le_mul h2 h3 h4 h5
    _ = R * ρ ^ (2 * s) := mul_comm _ _

/-- **All rooms from one disorder condition.** Any displacement `≤ K t_s ^ α` fits in the
sweep room, the commit room, and the room of a non-clearing stage, at every stage `s`. -/
theorem rooms_of_sigma {P : ScaleParams} (H : HorizonConfig P) (I : Incl P) (π : Par) {K α : ℝ}
    (hK : 0 ≤ K) (hα : 0 ≤ α) (hqρ : P.q ^ α ≤ π.ρ ^ 2)
    (hσ : K * (4 * P.σ ^ 2) ^ α ≤ (1 - π.τ) / 2 * (1 - π.ρ) * π.ρ * gapMin P) (s : ℕ) :
    RoomGE (Bf P H I π) s (BfMid P H I π) (s + 1) (K * H.clock s ^ α) ∧
    RoomGE (BfMid P H I π) (s + 1) (Bf P H I π) (s + 1) (K * H.clock s ^ α) ∧
    RoomGE (Bf P H I π) s (Bf P H I π) (s + 1) (K * H.clock s ^ α) ∧
    RoomGE (BfSplice P H I π s) s (BfSplice P H I π s) (s + 1) (K * H.clock s ^ α) := by
  have hb := budget_decay H hK hα hqρ hσ s
  have hτ := sub_pos.2 π.hτ1
  have hρ := sub_pos.2 π.hρ1
  have hρ0 := π.hρ0
  have hc : 0 ≤ (1 - π.τ) / 2 * (1 - π.ρ) * π.ρ ^ (2 * s) := by positivity
  have hx : (1 - π.τ) / 2 * (1 - π.ρ) * π.ρ * gapMin P * π.ρ ^ (2 * s) =
      (1 - π.τ) / 2 * (1 - π.ρ) * π.ρ ^ (2 * s + 1) * gapMin P := by rw [pow_succ]; ring
  rw [hx] at hb
  have hcommit := (room_commit H I π s).toGE (by positivity) hb
  have hB0 : 0 ≤ K * H.clock s ^ α := mul_nonneg hK (Real.rpow_nonneg (H.clock_pos s).le _)
  have hg : 0 ≤ gapMin P := by
    by_contra hneg
    have hlt : 0 < (1 - π.τ) / 2 * (1 - π.ρ) * π.ρ ^ (2 * s + 1) := by positivity
    linarith [mul_neg_of_pos_of_neg hlt (not_le.1 hneg)]
  have hle : (1 - π.τ) / 2 * (1 - π.ρ) * π.ρ ^ (2 * s + 1) ≤ (1 - π.τ) / 2 * (1 - π.ρ) * π.ρ ^ (2 * s) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_of_le_one hρ0.le π.hρ1.le (by omega)
  have hle2 : (1 - π.τ) / 2 * (1 - π.ρ) * π.ρ ^ (2 * s) ≤
      (1 - π.τ) / 2 * (1 - π.ρ) * (1 + π.ρ) * π.ρ ^ (2 * s) := by nlinarith [mul_nonneg hc hρ0.le]
  have hb1 := hb.trans (mul_le_mul_of_nonneg_right hle hg)
  have hb2 := hb1.trans (mul_le_mul_of_nonneg_right hle2 hg)
  exact ⟨(room_sweep H I π s).toGE hc hb1, hcommit,
    (room_noclear H I π s).toGE (by positivity) hb2, (room_splice H I π s).toGE hc hb1⟩

/-! ## 4. The explicit disorder threshold -/

/-- `σ ≤ sigThr K α R` implies `K (4 σ²) ^ α ≤ R`. -/
def sigThr (K α R : ℝ) : ℝ := (R / K) ^ (1 / (2 * α)) / 2

lemma sigThr_pos {K α R : ℝ} (hK : 0 < K) (hR : 0 < R) : 0 < sigThr K α R := by
  unfold sigThr; positivity

lemma sigThr_spec {K α R σ : ℝ} (hK : 0 < K) (hR : 0 < R) (hα : 0 < α) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ sigThr K α R) : K * (4 * σ ^ 2) ^ α ≤ R := by
  have hRK : 0 < R / K := div_pos hR hK
  have h1 : 2 * σ ≤ (R / K) ^ (1 / (2 * α)) := by unfold sigThr at hσ; linarith
  have h2 : (4 * σ ^ 2) ^ α ≤ R / K := by
    calc (4 * σ ^ 2) ^ α = ((2 * σ) ^ (2 : ℝ)) ^ α := by
          congr 1; rw [Real.rpow_two]; ring
      _ = (2 * σ) ^ (2 * α) := (Real.rpow_mul (by positivity) _ _).symm
      _ ≤ ((R / K) ^ (1 / (2 * α))) ^ (2 * α) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = R / K := by
          rw [← Real.rpow_mul hRK.le, one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  calc K * (4 * σ ^ 2) ^ α ≤ K * (R / K) := mul_le_mul_of_nonneg_left h2 hK.le
    _ = R := by field_simp

/-- Interpolation parameters adapted to the exponent `α`: start fraction `1/2`, `ρ = q^(α/2)`. -/
def Par.ofExp (q α : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < α) : Par where
  τ := 1 / 2
  ρ := q ^ (α / 2)
  hτ0 := by norm_num
  hτ1 := by norm_num
  hρ0 := Real.rpow_pos_of_pos hq0 _
  hρ1 := Real.rpow_lt_one hq0.le hq1 (by positivity)

lemma Par.ofExp_sq (q α : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < α) :
    (Par.ofExp q α hq0 hq1 hα).ρ ^ 2 = q ^ α := by
  change (q ^ (α / 2)) ^ 2 = q ^ α
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; congr 1; push_cast; ring

section Multiscale

open Anderson3D.Multiscale

/-- The smallest gap of `mkMultiscaleScaleParams`, a function of the band only. -/
def bandGap (δ : ℝ) : ℝ :=
  min (stage0mR δ - stage0mR δ / 2) <| min (4 * stage0MR - 2 * stage0MR) <|
  min (999 / 1000 - 1 / 2) <| min (2 - 1001 / 1000) <| min (1 / 3 - 1 / 1000) <|
  min 24 <| min (stage0mR δ / (4 * stage0MR ^ 2) - stage0mR δ / (8 * stage0MR ^ 2)) <|
  min (2 * (stage0mR δ)⁻¹ - (stage0mR δ)⁻¹) <| min (2 * stage0Csp - stage0Csp) <|
  min (stage0CbroadLo δ - stage0CbroadLo δ / 2) (2 * stage0CbroadHi δ - stage0CbroadHi δ)

lemma bandGap_pos {δ : ℝ} (hδ : 0 < δ) : 0 < bandGap δ := by
  have hm := stage0mR_pos hδ
  have hlo := stage0CbroadLo_pos hδ
  have hhi := hlo.trans_le (stage0Cbroad_le hδ)
  have hi := inv_pos.2 hm
  have hκ : 0 < stage0mR δ / (4 * stage0MR ^ 2) - stage0mR δ / (8 * stage0MR ^ 2) := by
    have h : stage0mR δ / (4 * stage0MR ^ 2) - stage0mR δ / (8 * stage0MR ^ 2) =
        stage0mR δ / (8 * stage0MR ^ 2) := by unfold stage0MR; ring
    rw [h]; unfold stage0MR; positivity
  unfold bandGap
  refine lt_min (by linarith) (lt_min (by unfold stage0MR; norm_num) (lt_min (by norm_num)
    (lt_min (by norm_num) (lt_min (by norm_num) (lt_min (by norm_num) (lt_min hκ
    (lt_min (by linarith) (lt_min (by unfold stage0Csp stage0Cdec; norm_num)
    (lt_min (by linarith) (by linarith))))))))))

/-- **Explicit disorder threshold** for a budget `K t_s ^ α`. It depends on the band, `q`, `α` and
`K` only. -/
def sigmaThresh (a b q α K : ℝ) : ℝ :=
  sigThr K α ((1 - 1 / 2) / 2 * (1 - q ^ (α / 2)) * q ^ (α / 2) * bandGap (bandDelta (bandU a b) (bandV a b)))

variable {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
  (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc) (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b)

lemma multiscale_gapMin :
    gapMin (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) =
      bandGap (bandDelta (bandU a b) (bandV a b)) := rfl

include ha hab hb hq_lo hq_lt1 in
lemma sigmaThresh_R_pos {α : ℝ} (hα : 0 < α) :
    0 < (1 - 1 / 2) / 2 * (1 - q ^ (α / 2)) * q ^ (α / 2) *
      bandGap (bandDelta (bandU a b) (bandV a b)) := by
  have huv := bandUV_spec ha hab hb
  have hq0 : 0 < q := by linarith
  have h1 : 0 < 1 - q ^ (α / 2) := sub_pos.2 (Real.rpow_lt_one hq0.le hq_lt1 (by positivity))
  have h2 := bandGap_pos (bandDelta_pos huv.1 huv.2.2.2.1)
  have h3 : (0 : ℝ) < 1 - 1 / 2 := by norm_num
  positivity

include ha hab hb hq_lo hq_lt1 in
lemma sigmaThresh_pos {α K : ℝ} (hα : 0 < α) (hK : 0 < K) : 0 < sigmaThresh a b q α K :=
  sigThr_pos hK (sigmaThresh_R_pos ha hab hb q hq_lo hq_lt1 hα)

/-- **Rooms for the multiscale parameters.** With `π = Par.ofExp q α` and `σ ≤ sigmaThresh`, the
budget `K t_s ^ α` fits in every room at every stage of every horizon. -/
theorem multiscale_rooms {α K : ℝ} (hα : 0 < α) (hK : 0 < K) (hσ : σ ≤ sigmaThresh a b q α K)
    (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt))
    (s : ℕ) :
    let I := multiscale_incl ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt
    let π := Par.ofExp q α (by linarith) hq_lt1 hα
    RoomGE (Bf _ H I π) s (BfMid _ H I π) (s + 1) (K * H.clock s ^ α) ∧
    RoomGE (BfMid _ H I π) (s + 1) (Bf _ H I π) (s + 1) (K * H.clock s ^ α) ∧
    RoomGE (Bf _ H I π) s (Bf _ H I π) (s + 1) (K * H.clock s ^ α) ∧
    RoomGE (BfSplice _ H I π s) s (BfSplice _ H I π s) (s + 1) (K * H.clock s ^ α) :=
  rooms_of_sigma H _ _ hK.le hα.le (Par.ofExp_sq q α (by linarith) hq_lt1 hα).ge
    (sigThr_spec hK (sigmaThresh_R_pos ha hab hb q hq_lo hq_lt1 hα) hα hσ0.le hσ) s

end Multiscale

/-! ## 5. From additive room to the consumers' margins -/

/-- Logarithms are absorbed by a small power: `t^α log(2/t) ≤ (2^ε/ε) t^(α-ε)`. -/
lemma rpow_mul_log_le {t α ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    t ^ α * Real.log (2 / t) ≤ 2 ^ ε / ε * t ^ (α - ε) := by
  have h1 : Real.log (2 / t) ≤ (2 / t) ^ ε / ε := Real.log_le_rpow_div (by positivity) hε
  calc t ^ α * Real.log (2 / t) ≤ t ^ α * ((2 / t) ^ ε / ε) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le _)
    _ = 2 ^ ε / ε * t ^ (α - ε) := by
        rw [Real.div_rpow (by norm_num) ht.le, Real.rpow_sub ht]; ring

/-- Relative loss of a lower constant (`hform_margin`, `c_broad`). -/
lemma lower_mul_margin {c c' ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε) (h : c' ≤ c - ε * c) :
    c' ≤ (1 + ε)⁻¹ * c := by
  have h1 : 1 - ε ≤ (1 + ε)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith
  linarith [mul_le_mul_of_nonneg_right h1 hc]

/-- Relative loss of an upper constant (`hform_margin`, `C_broad`). -/
lemma upper_mul_margin {C C' ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (h : C + 2 * ε * C ≤ C') : (1 - ε)⁻¹ * C ≤ C' := by
  have h1 : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by
    rw [← one_div, div_le_iff₀ (by linarith)]; nlinarith
  linarith [mul_le_mul_of_nonneg_right h1 hC]

section Consumers

variable {P : ScaleParams} {H : HorizonConfig P} {B : StageBuffers P H} {s : ℕ} {ε : ℝ}

/-- `hr_margin` of the first reset for `c_r_pre = B.c_r s`, `C_r_pre = B.C_r s`, against `bufP`. -/
theorem RoomGE.hr_margin (h : RoomGE B s B (s + 1) ε) (hO : StageBuffersOrd B) {θ : ℝ}
    (hθ : θ ≤ ε) : (bufP B hO (s + 1)).c_r ≤ B.c_r s - θ ∧ B.C_r s + θ ≤ (bufP B hO (s + 1)).C_r := by
  have h1 : B.c_r (s + 1) ≤ B.c_r s - θ := by linarith [h.c_r]
  have h2 : B.C_r s + θ ≤ B.C_r (s + 1) := by linarith [h.C_r]
  exact ⟨h1, h2⟩

/-- `hr_margin` of the second reset (`BfMid (s+1)` to `Bf (s+1)`), against `bufP Bf`. -/
theorem RoomGE.hr_margin_commit {Bm : StageBuffers P H} (h : RoomGE Bm (s + 1) B (s + 1) ε)
    (hO : StageBuffersOrd B) {θ : ℝ} (hθ : θ ≤ ε) :
    (bufP B hO (s + 1)).c_r ≤ Bm.c_r (s + 1) - θ ∧
      Bm.C_r (s + 1) + θ ≤ (bufP B hO (s + 1)).C_r := by
  have h1 : B.c_r (s + 1) ≤ Bm.c_r (s + 1) - θ := by linarith [h.c_r]
  have h2 : Bm.C_r (s + 1) + θ ≤ B.C_r (s + 1) := by linarith [h.C_r]
  exact ⟨h1, h2⟩

/-- The auxiliary drift fits: `ℓ √(w t_s) ≤ K t_s ^ α` when `C_ell ≤ K` and `α ≤ 1/2`. -/
theorem aux_step_le (H : HorizonConfig P) {K α ℓ : ℝ} (hℓ : ℓ ≤ P.C_ell)
    (hK : P.C_ell ≤ K) (hα : α ≤ 1 / 2) (s : ℕ) :
    ℓ * Real.sqrt (P.w * H.clock s) ≤ K * H.clock s ^ α := by
  have ht := H.clock_pos s
  have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
  have hC : 0 ≤ P.C_ell := P.hcell_pos.le.trans P.hcell_le
  have h1 : Real.sqrt (P.w * H.clock s) ≤ H.clock s ^ α := by
    calc Real.sqrt (P.w * H.clock s) ≤ Real.sqrt (H.clock s) :=
          Real.sqrt_le_sqrt (mul_le_of_le_one_left ht.le hw1)
      _ = H.clock s ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ ≤ H.clock s ^ α := Real.rpow_le_rpow_of_exponent_ge ht (H.clock_le_one s) hα
  exact mul_le_mul (hℓ.trans hK) h1 (Real.sqrt_nonneg _) (hC.trans hK)

/-- `aux_drift_buffered` with its room discharged. -/
theorem aux_drift {K α : ℝ} (h : RoomGE B s B (s + 1) (K * H.clock s ^ α)) (hK : P.C_ell ≤ K)
    (hα : α ≤ 1 / 2) (sd : SiteData) (hℓ0 : 0 ≤ sd.ℓ) (hℓ : sd.ℓ ≤ P.C_ell)
    (ha : |sd.a| ≤ B.M_aux s) (ξ : Bool) (G_xx : ℂ) :
    |(OrdinaryTile.auxSlotUpdate P (H.clock s) sd ξ G_xx).1.a| ≤ B.M_aux (s + 1) :=
  aux_drift_buffered B sd hℓ0 ha (by linarith [h.M_aux, aux_step_le H hℓ hK hα s]) ξ G_xx

end Consumers

end

end Anderson3D.Buf0
