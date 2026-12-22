import Anderson3D.MsdTileX
import Anderson3D.MsdLocColour
import Anderson3D.MomThmADef
import Anderson3D.MomAvgRun

/-!
# The constants of a stage of the finished run

Moment proof, steps 9, 12 and 15.

* `StageC`: all conditions on numbers which the sweep of a stage needs (`WtIn`, `TileSm`, and the conditions of `sweep_obs`).
* **`exists_stageC`**: they hold at every stage `s` of a group, with `β = t_{n'} / t_s`, `η = β / 4`, `ζ = Cζ √t_s`, and the drift of the
  whole sweep is at most `exp (-c S)`, `S = log (1 / t_m)`. The constants `c`, `S₀` do not depend on the horizon. The cuts are the same for all
  stages.
-/

namespace Anderson3D.MomRun

open Finset Filter
open scoped BigOperators Topology
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale Anderson3D.Msd
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.GapAUniform
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

/-- The cut systems used for the weight. -/
abbrev CutT (L : ℕ) [NeZero L] (n : ℕ) := CutSys (Torus3D L) (Option (Fin n × Torus3D L))

/-- **All conditions on numbers for the sweep of the stage `s`.** `κ` bounds the drift of the sweep. -/
structure StageC (z : Hz k) (A_pass C_pre : ℝ) (signOf : GlobalStageState z.H.L → Torus3D z.H.L → Bool) (s : Fin z.H.m) (C β ζ κ : ℝ) (p : ℕ)
    {n : ℕ} (Q : CutT z.H.L n) (S W : ℝ) : Prop where
  β0 : 0 < β
  βq : β ≤ z.P.q
  wt : WtIn (privFam z.I) A_pass C_pre signOf s Freedman.BPar (β / 4) (loP z.P) (upP z.P) (bmP z.P) Q (Rm z) (Cw (p + 1)) (kerK z.P C_pre) S W p
  sm : ∀ i, TileSm ((sched (privFam z.I) A_pass signOf s).cfg i) C_pre Freedman.BPar β ζ (β / 4) (loP z.P) (upP z.P) (bmP z.P)
  ζ1 : ζ ≤ 1
  η0 : z.H.clock s ^ (1 / 2 : ℝ) ≤ β / 4
  num : (1 + ζ) ^ 2 * (1 - β) * (1 + xiC C (z.H.clock s)) ≤ 1 - β / 4
  tst : z.H.clock s ≤ schedTstar z.I.B
  drift : 2 * (4096 * (2 * S * (2 + Cw (p + 1)))) ≤ κ
  err : (sched (privFam z.I) A_pass signOf s).order.length * ((2 * S + 1) *
    ((sched (privFam z.I) A_pass signOf s).order.length * errT (Fintype.card (Torus3D z.H.L)) W (z.H.clock s))) ≤
      2 * S * Fintype.card (Torus3D z.H.L)

/-- The number of tiles of a sweep. -/
lemma order_le (z : Hz k) (A_pass : ℝ) (signOf : GlobalStageState z.H.L → Torus3D z.H.L → Bool) (s : Fin z.H.m) :
    (sched (privFam z.I) A_pass signOf s).order.length ≤ Fintype.card (Torus3D z.H.L) := by
  classical
  have h1 : (sched (privFam z.I) A_pass signOf s).order.length ≤ (sched (privFam z.I) A_pass signOf s).nT := by
    have := (sched_valid (privFam z.I) A_pass signOf s).order_nodup.length_le_card
    rwa [Fintype.card_fin] at this
  refine h1.trans ?_
  have hne : ∀ i : Fin (z.I.grid s).nT, ∃ x, x ∈ (z.I.cfg s i false).Q_tile := fun i => by
    have h2 := z.I.one_le_numSlots s i false
    exact ⟨_, List.mem_toFinset.2 (List.getElem_mem (show 0 < (z.I.cfg s i false).slotList.length from h2))⟩
  choose f hf using hne
  have hinj : Function.Injective f := fun i j h => by
    by_contra hij
    exact disjoint_left.1 (tile_disjoint z.I s hij) (hf i) (h ▸ hf j)
  have := Fintype.card_le_of_injective f hinj
  rwa [Fintype.card_fin] at this

lemma num_le {β ζ ξ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ β / 8) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ β / 8) :
    (1 + ζ) ^ 2 * (1 - β) * (1 + ξ) ≤ 1 - β / 4 := by
  have h1 : (1 + ζ) ^ 2 ≤ (1 + β / 8) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : (1 + ζ) ^ 2 * (1 - β) * (1 + ξ) ≤ (1 + β / 8) ^ 2 * (1 - β) * (1 + β / 8) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h1 (by linarith)) (by linarith) (by linarith) (mul_nonneg (sq_nonneg _) (by linarith))
  refine h2.trans ?_
  have h3 : (1 + β / 8) ^ 2 * (1 - β) * (1 + β / 8) = 1 - β * (5 / 8) - β ^ 2 * (21 / 64) - β ^ 3 * (23 / 512) - β ^ 4 / 512 := by ring
  rw [h3]
  have : 0 ≤ β ^ 2 := by positivity
  have : 0 ≤ β ^ 3 := by positivity
  have : 0 ≤ β ^ 4 := by positivity
  linarith

/-! ### Large `S` -/

lemma ev_exp (K : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ S : ℝ in atTop, K * Real.exp (-(c * S)) ≤ 1 := by
  have h1 : Tendsto (fun S : ℝ => K * Real.exp (-(c * S))) atTop (𝓝 (K * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul K
  rw [mul_zero] at h1
  exact h1.eventually_le_const one_pos

lemma ev_lin (K : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ S : ℝ in atTop, K * (1 + S) * Real.exp (-(c * S)) ≤ 1 := by
  filter_upwards [ev_exp (|K| * (1 + 2 / c)) (half_pos hc), eventually_ge_atTop 0] with S h hS
  have h2 : S ≤ 2 / c * Real.exp (c / 2 * S) := by
    have h3 := Real.add_one_le_exp (c / 2 * S)
    calc S = 2 / c * (c / 2 * S) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : 1 + S ≤ (1 + 2 / c) * Real.exp (c / 2 * S) := by
    have : 1 ≤ Real.exp (c / 2 * S) := Real.one_le_exp (by positivity)
    linarith
  calc K * (1 + S) * Real.exp (-(c * S)) ≤ |K| * ((1 + 2 / c) * Real.exp (c / 2 * S)) * Real.exp (-(c * S)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self K) h4 (by linarith) (abs_nonneg K)) (Real.exp_pos _).le
    _ = |K| * (1 + 2 / c) * (Real.exp (c / 2 * S) * Real.exp (-(c * S))) := by ring
    _ = |K| * (1 + 2 / c) * Real.exp (-(c / 2 * S)) := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ 1 := h

lemma ev_double (K M : ℝ) : ∀ᶠ S : ℝ in atTop, Real.exp (K + M * S + M * S ^ 2) * Real.exp (-Real.exp (1 / 100 * S)) ≤ 1 := by
  have h1 := (isLittleO_pow_exp_pos_mul_atTop (k := 2) (show (0 : ℝ) < 1 / 100 by norm_num)).bound
    (show (0 : ℝ) < (|K| + 2 * |M| + 1)⁻¹ by positivity)
  filter_upwards [h1, eventually_ge_atTop 1] with S h hS
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
  rw [← Real.exp_add, Real.exp_le_one_iff]
  have h2 : S ≤ S ^ 2 := by nlinarith
  have h3 : 1 ≤ S ^ 2 := by nlinarith
  have a1 : K ≤ |K| * S ^ 2 := (le_abs_self K).trans (le_mul_of_one_le_right (abs_nonneg K) h3)
  have a2 : M * S ≤ |M| * S ^ 2 := mul_le_mul (le_abs_self M) h2 (by linarith) (abs_nonneg M)
  have a3 : M * S ^ 2 ≤ |M| * S ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)
  nlinarith

/-- The constant of the reference parameters is at least one. -/
lemma AP_one (P : ScaleParams) {C_pre : ℝ} (hCp : 1 ≤ C_pre) (B_cap : ℕ) : 1 ≤ AP P C_pre B_cap := by
  have h1 := kerK_ge P hCp
  have h2 : 0 < dispC P C_pre := dispC_pos
  have h3 := dispK_ge P hCp
  have h4 : 0 ≤ slotGammaMeanConst C_pre P.C_r P.c_A := zero_le_two.trans (le_max_left _ _)
  have h5 : 0 ≤ slotGammaSecConst C_pre P.C_r P.c_A := (by norm_num : (0 : ℝ) ≤ 24).trans (le_max_left _ _)
  have h6 : (0 : ℝ) ≤ (5 * ((B_cap + 1) : ℝ)) ^ 3 := by positivity
  have h7 := ratio_ge P
  have h7' : 0 ≤ upP P / loP P := zero_le_one.trans h7
  have h8 : 0 ≤ bmP P := sq_nonneg _
  have h9 : 0 ≤ aP P C_pre := by unfold aP; positivity
  have h10 : 0 ≤ 4 * aP P C_pre * (upP P / loP P) := by positivity
  have h11 : 0 ≤ bmP P * (upP P / loP P) := by positivity
  have h12 : 0 < P.C_A := P.hcA_pos.trans_le P.hcA_le
  unfold AP
  linarith [abs_nonneg (pvK P), abs_nonneg (gainK P C_pre B_cap)]

/-! ### The numbers of a stage -/

/-- The exponent of the final bounds. -/
def cS : ℝ := Freedman.aStarPar / 100

lemma cS_pos : 0 < cS := by unfold cS Freedman.aStarPar Freedman.sPar; norm_num

lemma aStar_half : Freedman.aStarPar ≤ 1 / 2 := by unfold Freedman.aStarPar Freedman.sPar; norm_num

/-- The logarithmic factor of a tile. -/
def lgC : ℝ := 22 + |Real.log (schedC Freedman.BPar)|

lemma lgC_nn : 0 ≤ lgC := by unfold lgC; positivity

/-- **Pure numbers.** `X = Xq A β (p + 1)` against a power of the clock, for all stages of a group at once. -/
theorem num_X {A K K₀ δ : ℝ} (hA1 : 1 ≤ A) (hK0 : 0 ≤ K) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ S₀ : ℝ, 1 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S → ∀ p : ℕ, ((p + 1 : ℕ) : ℝ) ≤ K₀ * S ^ (1 - δ) → ∀ β : ℝ, 0 < β → β ≤ 1 →
      (1 * (((p + 1 : ℕ) : ℝ) * S) ^ 40)⁻¹ ≤ β → 1 ≤ Xq A β (p + 1) ∧ Xq A β (p + 1) ≤ Real.exp S ∧
        16384 * (Real.exp (-(cS / 4 * S)) * Xq A β (p + 1) ^ 2) ≤ Real.exp (-(cS / 16 * S)) ∧
        ∀ t : ℝ, 0 < t → t ≤ Real.exp (-(1 / 100 * S)) → Xq A β (p + 1) ^ 12 * t ^ Freedman.aStarPar ≤ 1 ∧ K * t ^ Freedman.aStarPar ≤ β ∧
          Xq A β (p + 1) ^ 102 * t ^ Freedman.aStarPar * (lgC * (1 + S)) ≤ Real.exp (-(cS / 4 * S)) := by
  have hc0 := cS_pos
  have hc1 : cS ≤ 1 := by unfold cS; linarith [aStar_half]
  obtain ⟨S₁, hS₁, hX⟩ := X_small (A := A) (κ := 1) (K₀ := K₀) hA1 le_rfl hδ hδ1 (show 0 < cS / 8 by positivity) 40 200
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop S₁).and ((ev_exp K (half_pos hc0)).and
    ((ev_lin lgC (half_pos hc0)).and (ev_exp 16384 (show 0 < cS / 16 by positivity))))))
  refine ⟨max 1 S₀, le_max_left _ _, fun S hS p hp β hβ0 hβ1 hβlo => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := hS₀ S ((le_max_right _ _).trans hS)
  have hS0 : 0 < S := by linarith
  set X := Xq A β (p + 1) with hXd
  have hq1 : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 p
  have hr1 : 1 ≤ 4 * ((p + 1 : ℕ) : ℝ) / β := by rw [one_le_div hβ0]; linarith
  have hXA : 4 * ((p + 1 : ℕ) : ℝ) / β ≤ X := by
    rw [hXd]; unfold Xq
    exact (le_self_pow₀ hr1 (by omega)).trans (le_mul_of_one_le_left (by positivity) hA1)
  have hX1 : 1 ≤ X := hr1.trans hXA
  have hXβ : β⁻¹ ≤ X := by
    refine le_trans ?_ hXA
    rw [← one_div]; exact div_le_div_of_nonneg_right (by linarith) hβ0.le
  have hXe : ∀ j ≤ 200, X ^ j ≤ Real.exp (cS / 8 * S) := fun j hj =>
    (pow_le_pow_right₀ hX1 hj).trans (hX S e2 (p + 1) (Nat.le_add_left 1 p) hp β hβ0 hβlo)
  have hXe1 : X ≤ Real.exp (cS / 8 * S) := by
    have := hXe 1 (by norm_num)
    rwa [_root_.pow_one] at this
  have hcS : 0 ≤ cS * S := by positivity
  refine ⟨hX1, hXe1.trans (Real.exp_le_exp.2 (by nlinarith)), ?_, fun t ht0 htS => ?_⟩
  · calc 16384 * (Real.exp (-(cS / 4 * S)) * X ^ 2) ≤ 16384 * (Real.exp (-(cS / 4 * S)) * Real.exp (cS / 8 * S)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hXe 2 (by norm_num)) (Real.exp_pos _).le) (by norm_num)
      _ = 16384 * (Real.exp (-(cS / 16 * S)) * Real.exp (-(cS / 16 * S))) := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ = 16384 * Real.exp (-(cS / 16 * S)) * Real.exp (-(cS / 16 * S)) := by ring
      _ ≤ 1 * Real.exp (-(cS / 16 * S)) := mul_le_mul_of_nonneg_right e5 (Real.exp_pos _).le
      _ = _ := one_mul _
  have hα0 : 0 < Freedman.aStarPar := by unfold Freedman.aStarPar Freedman.sPar; norm_num
  have hta : t ^ Freedman.aStarPar ≤ Real.exp (-(cS * S)) := by
    refine (Real.rpow_le_rpow ht0.le htS hα0.le).trans_eq ?_
    rw [← Real.exp_mul]; congr 1; unfold cS; ring
  have hta0 : 0 < t ^ Freedman.aStarPar := Real.rpow_pos_of_pos ht0 _
  have hj : ∀ j ≤ 200, X ^ j * t ^ Freedman.aStarPar ≤ Real.exp (-(cS / 2 * S)) * Real.exp (-(3 * cS / 8 * S)) := fun j hj => by
    refine (mul_le_mul (hXe j hj) hta hta0.le (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h38 : Real.exp (-(3 * cS / 8 * S)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h12 : Real.exp (-(cS / 2 * S)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨(hj 12 (by norm_num)).trans ((mul_le_mul h12 h38 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)), ?_, ?_⟩
  · have h1 : K * t ^ Freedman.aStarPar * X ≤ 1 := by
      have h2 := hj 1 (by norm_num)
      rw [_root_.pow_one] at h2
      calc K * t ^ Freedman.aStarPar * X = K * (X * t ^ Freedman.aStarPar) := by ring
        _ ≤ K * (Real.exp (-(cS / 2 * S)) * Real.exp (-(3 * cS / 8 * S))) := mul_le_mul_of_nonneg_left h2 hK0
        _ = K * Real.exp (-(cS / 2 * S)) * Real.exp (-(3 * cS / 8 * S)) := by ring
        _ ≤ 1 * 1 := mul_le_mul e3 h38 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    have h3 : K * t ^ Freedman.aStarPar ≤ X⁻¹ := by rw [← one_div, le_div_iff₀ (by linarith)]; exact h1
    exact h3.trans ((inv_le_comm₀ (by linarith) hβ0).2 hXβ)
  · have hl : 0 ≤ lgC * (1 + S) := mul_nonneg lgC_nn (by linarith)
    calc _ ≤ Real.exp (-(cS / 2 * S)) * Real.exp (-(3 * cS / 8 * S)) * (lgC * (1 + S)) :=
          mul_le_mul_of_nonneg_right (hj 102 (by norm_num)) hl
      _ = lgC * (1 + S) * Real.exp (-(cS / 2 * S)) * Real.exp (-(3 * cS / 8 * S)) := by ring
      _ ≤ 1 * Real.exp (-(cS / 4 * S)) := mul_le_mul e4 (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le zero_le_one
      _ = _ := one_mul _

/-! ### One tile -/

section Tile

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- **The conditions of one tile and the drift of all its slots.** -/
theorem tile_stage (T : TileConfig P H s l) {C_pre β ζ X S Sv : ℝ} {p : ℕ} (hcap : T.B_cap = Freedman.BPar) (hC : T.C_tile = schedC Freedman.BPar)
    (hsl : SlotSmall T C_pre) (hN : 1 ≤ T.numSlots) (hb : Big P C_pre Freedman.BPar X) (hw : Cw (p + 1) ≤ X)
    (hl0 : 0 ≤ lamC (upP P / loP P) (β / 4) (kerK P C_pre) (bmP P) (p + 1)) (hl : lamC (upP P / loP P) (β / 4) (kerK P C_pre) (bmP P) (p + 1) ≤ X)
    (hk0 : 0 ≤ bmP P * ((β / 4)⁻¹ * (upP P / loP P))) (hk : bmP P * ((β / 4)⁻¹ * (upP P / loP P)) ≤ X)
    (hβ0 : 0 < β) (hβq : β ≤ P.q) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ β / 8) (hξ : xiT T C_pre ≤ β / 8) (h12 : X ^ 12 * T.t ^ Freedman.aStarPar ≤ 1)
    (hS : Real.exp (-S) ≤ T.t) (hdr : X ^ 102 * T.t ^ Freedman.aStarPar * (lgC * (1 + S)) ≤ Sv) :
    TileSm T C_pre Freedman.BPar β ζ (β / 4) (loP P) (upP P) (bmP P) ∧
      0 ≤ driftT T C_pre Freedman.BPar (β / 4) (loP P) (upP P) (bmP P) (Cw (p + 1)) (lamC (upP P / loP P) (β / 4) (kerK P C_pre) (bmP P) (p + 1))
        (kerK P C_pre) ∧
      driftT T C_pre Freedman.BPar (β / 4) (loP P) (upP P) (bmP P) (Cw (p + 1)) (lamC (upP P / loP P) (β / 4) (kerK P C_pre) (bmP P) (p + 1))
        (kerK P C_pre) * (1 + Cw (p + 1)) * ∑ j ∈ range T.numSlots, 1 / ((T.numSlots - j : ℕ) : ℝ) ≤ Sv := by
  obtain ⟨w1, -, -⟩ := Cw_ge (p + 1)
  have hw0 : 0 ≤ Cw (p + 1) := by linarith
  have hX2 := hb.two
  have ht0 := T.t_pos
  have hd := drift_num hb (T := T) hcap.le hw0 hw hl0 hl (by linarith [kerK_ge P hb.C1]) hb.kK hk0 hk
  refine ⟨tileSm hb (T := T) hcap.le hsl.sm hsl.den hβ0 hβq hζ0 hζ hξ (loP_pos _) le_rfl le_rfl le_rfl hk0 hk h12, hd.1, ?_⟩
  have hhalf := hsl.sm.ht_half
  have h1 := harmonic_const_sum_le T hN hhalf (C := 1) zero_le_one
  have hlogt : Real.log (2 / T.t) ≤ 1 + S := by
    rw [Real.log_div two_ne_zero ht0.ne']
    have h3 : -S ≤ Real.log T.t := by rwa [Real.le_log_iff_exp_le ht0]
    linarith [Real.log_two_lt_d9]
  have hlog0 : 0 ≤ Real.log (2 / T.t) := Real.log_nonneg (by rw [one_le_div ht0]; linarith)
  have h2 : ∑ j ∈ range T.numSlots, 1 / ((T.numSlots - j : ℕ) : ℝ) ≤ lgC * (1 + S) := by
    refine h1.trans ?_
    rw [one_mul, hC]
    exact mul_le_mul (add_le_add le_rfl (le_abs_self _)) hlogt hlog0 lgC_nn
  have h3 : 1 + Cw (p + 1) ≤ X ^ 2 := by nlinarith
  refine le_trans ?_ hdr
  refine mul_le_mul ?_ h2 (sum_nonneg fun _ _ => by positivity) (by positivity)
  calc _ ≤ X ^ 100 * T.t ^ Freedman.aStarPar * X ^ 2 := mul_le_mul hd.2 h3 (by linarith) (by positivity)
    _ = _ := by ring

end Tile

/-! ### The error of the localization -/

lemma exp3_ge : (19 : ℝ) ≤ Real.exp 3 := by
  have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith [Real.exp_one_gt_d9]) 3)

theorem err_num (K₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ S₀ : ℝ, 1 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S → ∀ (p : ℕ) (L N Cv W len t Sv : ℝ),
    ((p + 1 : ℕ) : ℝ) ≤ K₀ * S ^ (1 - δ) → 0 ≤ L → L ≤ 4 * Real.exp (20 * S) → N = L ^ 3 → 0 ≤ Cv → Cv ≤ Real.exp S →
    W = Cv * (1 + (3 * L) ^ (p + 1)) → 0 ≤ len → len ≤ N → 0 < t → t ≤ Real.exp (-(1 / 100 * S)) → Real.exp (-S) ≤ Sv → Sv ≤ 1 →
      len * ((2 * Sv + 1) * (len * errT N W t)) ≤ 2 * Sv * N := by
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1 (ev_double 12 (23 * |K₀| + 122))
  refine ⟨max 1 S₀, le_max_left _ _, ?_⟩
  intro S hS p L N Cv W len t Sv hp hL0 hLe hN hCv0 hCv hW hl0 hlN ht0 htS hSv hSv1
  have e1 : 1 ≤ S := (le_max_left _ _).trans hS
  have e8 := hS₀ S ((le_max_right _ _).trans hS)
  have hS0 : 0 < S := by linarith
  have hSv0 : 0 ≤ Sv := (Real.exp_pos _).le.trans hSv
  have hN0 : 0 ≤ N := hl0.trans hlN
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have h1 : 3 * L ≤ Real.exp (23 * S) := by
    calc 3 * L ≤ 12 * Real.exp (20 * S) := by linarith
      _ ≤ Real.exp 3 * Real.exp (20 * S) := mul_le_mul_of_nonneg_right (by linarith [exp3_ge]) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h2 : ((p + 1 : ℕ) : ℝ) ≤ |K₀| * S := by
    refine hp.trans (mul_le_mul (le_abs_self _) ?_ (Real.rpow_nonneg hS0.le _) (abs_nonneg _))
    exact (Real.rpow_le_rpow_of_exponent_le e1 (by linarith)).trans_eq (Real.rpow_one S)
  have h3 : (3 * L) ^ (p + 1) ≤ Real.exp (23 * |K₀| * S ^ 2) := by
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 23 * S by linarith)
    linarith
  have h4 : (1 : ℝ) ≤ Real.exp (23 * |K₀| * S ^ 2) := Real.one_le_exp (by positivity)
  have hWe : W ≤ 2 * Real.exp (S + 23 * |K₀| * S ^ 2) := by
    calc W ≤ Real.exp S * (2 * Real.exp (23 * |K₀| * S ^ 2)) := by
          rw [hW]; exact mul_le_mul hCv (by linarith) (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [Real.exp_add]; ring
  have hNe : N ≤ 64 * Real.exp (60 * S) := by
    rw [hN]
    refine (pow_le_pow_left₀ hL0 hLe 3).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num
    ring_nf
  have h5 : Real.exp (-(1 / t)) ≤ Real.exp (-Real.exp (1 / 100 * S)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [le_div_iff₀ ht0]
    calc Real.exp (1 / 100 * S) * t ≤ Real.exp (1 / 100 * S) * Real.exp (-(1 / 100 * S)) :=
          mul_le_mul_of_nonneg_left htS (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h6 : (24576 : ℝ) ≤ Real.exp 12 := by
    have h7 : Real.exp 12 = Real.exp 3 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h7]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp3_ge 4)
  have h8 : N * N * (3 * W) ≤ Real.exp (12 + (23 * |K₀| + 121) * S + (23 * |K₀| + 122) * S ^ 2) := by
    calc N * N * (3 * W) ≤ (64 * Real.exp (60 * S)) * (64 * Real.exp (60 * S)) * (3 * (2 * Real.exp (S + 23 * |K₀| * S ^ 2))) := by
          gcongr
      _ = 24576 * Real.exp (121 * S + 23 * |K₀| * S ^ 2) := by
          rw [show 121 * S + 23 * |K₀| * S ^ 2 = 60 * S + 60 * S + (S + 23 * |K₀| * S ^ 2) by ring, Real.exp_add (60 * S + 60 * S),
            Real.exp_add (60 * S)]; ring
      _ ≤ Real.exp 12 * Real.exp (121 * S + 23 * |K₀| * S ^ 2) := mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
      _ ≤ _ := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have a1 : 0 ≤ |K₀| * S := by positivity
          have a2 : 0 ≤ S ^ 2 := by positivity
          linarith
  have h9 : N * N * (3 * W) * Real.exp (-(1 / t)) ≤ Sv := by
    calc _ ≤ Real.exp (12 + (23 * |K₀| + 121) * S + (23 * |K₀| + 122) * S ^ 2) * Real.exp (-Real.exp (1 / 100 * S)) :=
          mul_le_mul h8 h5 (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (12 + (23 * |K₀| + 122) * S + (23 * |K₀| + 122) * S ^ 2) * Real.exp (-Real.exp (1 / 100 * S)) * Real.exp (-S) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ 1 * Real.exp (-S) := mul_le_mul_of_nonneg_right e8 (Real.exp_pos _).le
      _ ≤ Sv := by rw [one_mul]; exact hSv
  have hE0 := (Real.exp_pos (-(1 / t))).le
  unfold errT
  calc len * ((2 * Sv + 1) * (len * (N * (W * (2 * Real.exp (-(1 / t))))))) ≤ N * (3 * (N * (N * (W * (2 * Real.exp (-(1 / t))))))) := by
        gcongr
        linarith
    _ = 2 * (N * N * (3 * W) * Real.exp (-(1 / t))) * N := by ring
    _ ≤ 2 * Sv * N := by gcongr

lemma drift_le {w X e e' : ℝ} (hw : w ≤ X) (hX : 2 ≤ X) (he : 0 ≤ e) (h : 16384 * (e * X ^ 2) ≤ e') :
    2 * (4096 * (2 * e * (2 + w))) ≤ e' := by
  have h1 : 2 + w ≤ X ^ 2 := by nlinarith
  calc 2 * (4096 * (2 * e * (2 + w))) = 16384 * (e * (2 + w)) := by ring
    _ ≤ 16384 * (e * X ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 he) (by norm_num)
    _ ≤ e' := h

/-! ### The theorem -/

/-- The factor in front of the power of the clock. -/
def kS (P : ScaleParams) (C_pre Cζ C : ℝ) : ℝ := 8 * (Cζ + P.C_r ^ 2 + C_pre * (P.C_A / P.c_r) + C ^ 2 + C * (C * C) + 1)

/-- The small terms of a stage, from one bound. -/
lemma small_parts {P : ScaleParams} {C_pre Cζ C β t : ℝ} (hCp : 1 ≤ C_pre) (hCζ : 0 ≤ Cζ) (hC : 1 ≤ C) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (h : kS P C_pre Cζ C * t ^ Freedman.aStarPar ≤ β) :
    Cζ * Real.sqrt t ≤ β / 8 ∧ t * P.C_r ^ 2 + C_pre * t ^ Freedman.aStarPar * (P.C_A / P.c_r) ≤ β / 8 ∧ xiC C t ≤ β / 8 ∧
      t ^ (1 / 2 : ℝ) ≤ β / 4 := by
  have hr := P.hcr_pos
  have hCA : 0 < P.C_A := P.hcA_pos.trans_le P.hcA_le
  have hC0 : 0 < C := by linarith
  have hCp0 : 0 < C_pre := by linarith
  have hta0 : 0 < t ^ Freedman.aStarPar := Real.rpow_pos_of_pos ht0 _
  have p1 : 0 ≤ P.C_r ^ 2 := sq_nonneg _
  have p2 : 0 ≤ C_pre * (P.C_A / P.c_r) := by positivity
  have p3 : 0 ≤ C ^ 2 := by positivity
  have p4 : 0 ≤ C * (C * C) := by positivity
  have hpart : ∀ {x : ℝ}, 8 * x ≤ kS P C_pre Cζ C → x * t ^ Freedman.aStarPar ≤ β / 8 := fun {x} hx => by
    have := mul_le_mul_of_nonneg_right hx hta0.le
    linarith
  have hts : ∀ e : ℝ, Freedman.aStarPar ≤ e → t ^ e ≤ t ^ Freedman.aStarPar := fun e he => Real.rpow_le_rpow_of_exponent_ge ht0 ht1 he
  have hhalf := hts (1 / 2) aStar_half
  have htα : t ≤ t ^ Freedman.aStarPar := by have := hts 1 (by linarith [aStar_half]); rwa [Real.rpow_one] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_left hhalf hCζ).trans (hpart (by unfold kS; linarith))
  · have h1 : t * P.C_r ^ 2 + C_pre * t ^ Freedman.aStarPar * (P.C_A / P.c_r) ≤
        (P.C_r ^ 2 + C_pre * (P.C_A / P.c_r)) * t ^ Freedman.aStarPar := by
      have := mul_le_mul_of_nonneg_right htα p1
      linarith
    exact h1.trans (hpart (by unfold kS; linarith))
  · have h1 : xiC C t ≤ (C ^ 2 + C * (C * C)) * t ^ Freedman.aStarPar := by
      have := mul_le_mul_of_nonneg_right htα p3
      unfold xiC
      linarith
    exact h1.trans (hpart (by unfold kS; linarith))
  · have h2 := hpart (x := 1) (by unfold kS; linarith)
    have h3 : 0 ≤ t ^ Freedman.aStarPar := hta0.le
    linarith

set_option maxHeartbeats 1000000 in
/-- **The constants of all stages of a group.** `c`, `S₀` do not depend on the horizon; the cuts `Q` do not depend on the stage. -/
theorem exists_stageC (k : Consts3 ha hab hb) {C_pre Cζ C K₀ δ : ℝ} (hCp : 1 ≤ C_pre) (hCζ : 0 ≤ Cζ) (hC : 1 ≤ C) (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ c S₀ : ℝ, 0 < c ∧ 1 ≤ S₀ ∧ ∀ z : Hz k, (∀ s i, SlotSmall (z.I.cfg s i false) C_pre) →
      (z.H.L : ℝ) ≤ 4 * (z.H.clock z.H.m) ^ (-20 : ℝ) → S₀ ≤ Sz z → ∀ p : ℕ, ((p + 1 : ℕ) : ℝ) ≤ K₀ * Sz z ^ (1 - δ) →
      ∃ (n : ℕ) (Q : CutT z.H.L n) (S W : ℝ), ∀ (s : Fin z.H.m) (n' : ℕ), s.val < n' → Sz z / 100 ≤ z.H.zClock s →
        z.H.clock s ≤ (((p + 1 : ℕ) : ℝ) * Sz z) ^ 40 * z.H.clock n' →
        ∀ (A_pass : ℝ) (signOf : GlobalStageState z.H.L → Torus3D z.H.L → Bool),
          StageC z A_pass C_pre signOf s C (z.H.clock n' / z.H.clock s) (Cζ * Real.sqrt (z.H.clock s)) (Real.exp (-(c * Sz z))) p Q S W := by
  have hr := (refP k).hcr_pos
  have hCA : 0 < (refP k).C_A := (refP k).hcA_pos.trans_le (refP k).hcA_le
  have hK0 : 0 ≤ kS (refP k) C_pre Cζ C := by
    have hC0 : 0 < C := by linarith
    have hCp0 : 0 < C_pre := by linarith
    unfold kS; positivity
  obtain ⟨S₁, hS₁, h1⟩ := num_X (K₀ := K₀) (AP_one (refP k) hCp Freedman.BPar) hK0 hδ hδ1
  obtain ⟨S₂, hS₂, h2⟩ := err_num K₀ hδ
  obtain ⟨S₃, hS₃⟩ := eventually_atTop.1 ((ev_exp (schedTstar Freedman.BPar)⁻¹ (show (0 : ℝ) < 1 / 100 by norm_num)).and
    (ev_exp (12 * ((Freedman.BPar : ℝ) + 1)) (show (0 : ℝ) < 1 / 10 ^ 20 by norm_num)))
  refine ⟨cS / 16, max S₁ (max S₂ S₃), by have := cS_pos; positivity, hS₁.trans (le_max_left _ _), ?_⟩
  intro z hslot hL hS p hp
  have g1 := (le_max_left _ _).trans hS
  have g2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hS
  obtain ⟨e6, e7⟩ := hS₃ _ (((le_max_right _ _).trans (le_max_right _ _)).trans hS)
  have hS1 : 1 ≤ Sz z := hS₁.trans g1
  have hτ0 : 0 < z.H.clock z.H.m := z.H.clock_pos _
  have hτe : ∀ e : ℝ, (z.H.clock z.H.m) ^ e = Real.exp (-(e * Sz z)) := fun e => clock_rpow z e
  have hanti : ∀ i j, i ≤ j → z.H.clock j ≤ z.H.clock i := fun i j hij => by
    rw [clock_eq_clock0_mul_pow z.P z.H i, clock_eq_clock0_mul_pow z.P z.H j]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one z.P.hq0.le z.P.hq_lt1.le hij) (z.H.clock_pos 0).le
  -- the scale of the weight, the same for all stages
  have hL8 := z.H.hL_ge8
  have hR1 : 1 ≤ Rm z := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ0 (z.H.clock_le_one _) (by norm_num)
  have hR0 : 0 < Rm z := by linarith
  obtain ⟨hcuts, n, Q, hQ, hlow⟩ := exists_cuts (L := z.H.L) (by omega) hR1 p
  obtain ⟨w1, w2, w3⟩ := Cw_ge (p + 1)
  have hCw0 : 0 ≤ Cw (p + 1) := by linarith
  have hSv1 : Real.exp (-(cS / 4 * Sz z)) ≤ 1 := by
    have : 0 ≤ cS / 4 * Sz z := by have := cS_pos; positivity
    exact Real.exp_le_one_iff.2 (by linarith)
  have hρW : ∀ x y, rhoW (dT z.H.L) (Rm z) (p + 1) x y ≤ 1 + (3 * (z.H.L : ℝ)) ^ (p + 1) := fun x y => by
    unfold rhoW
    refine add_le_add le_rfl (pow_le_pow_left₀ (div_nonneg (dT_met.nn _ _) hR0.le) ?_ _)
    refine (div_le_self (dT_met.nn _ _) hR1).trans ?_
    unfold dT; exact_mod_cast torusL1Dist_le_three_L z.H.L x y
  have hLe : (z.H.L : ℝ) ≤ 4 * Real.exp (20 * Sz z) := by
    rw [hτe] at hL
    refine hL.trans_eq ?_
    congr 2; ring
  refine ⟨n, Q, Real.exp (-(cS / 4 * Sz z)), Cw (p + 1) * (1 + (3 * (z.H.L : ℝ)) ^ (p + 1)), ?_⟩
  intro s n' hsn hzs hcl A_pass signOf
  -- the clocks
  have ht0 : 0 < z.H.clock s := z.H.clock_pos _
  have ht1 : z.H.clock s ≤ 1 := z.H.clock_le_one _
  have hτt : z.H.clock z.H.m ≤ z.H.clock s := hanti _ _ s.2.le
  have hτS : Real.exp (-Sz z) ≤ z.H.clock s := by
    have := hτe 1
    rw [Real.rpow_one, one_mul] at this
    exact this ▸ hτt
  have htS : z.H.clock s ≤ Real.exp (-(1 / 100 * Sz z)) := (clock_late hzs le_rfl).trans_eq (hτe _)
  -- the ratio
  have hcn : 0 < z.H.clock n' := z.H.clock_pos _
  have hq0 : 0 < ((p + 1 : ℕ) : ℝ) * Sz z := by positivity
  obtain ⟨β, hβ⟩ : ∃ β, β = z.H.clock n' / z.H.clock s := ⟨_, rfl⟩
  rw [← hβ]
  have hβ0 : 0 < β := hβ ▸ div_pos hcn ht0
  have hβq : β ≤ z.P.q := by
    rw [hβ, div_le_iff₀ ht0]
    exact (hanti (s.val + 1) n' hsn).trans_eq (z.H.clock_succ _)
  have hβ1 : β ≤ 1 := hβq.trans z.P.hq_lt1.le
  have hβlo : (1 * (((p + 1 : ℕ) : ℝ) * Sz z) ^ 40)⁻¹ ≤ β := by
    rw [one_mul, inv_le_comm₀ (by positivity) hβ0, hβ, inv_div, div_le_iff₀ hcn]; exact hcl
  -- the numbers
  obtain ⟨b1, b2, ⟨b3, b4⟩, b5, b6⟩ := big_X z.P hCp Freedman.BPar hβ0 hβ1 (Nat.le_add_left 1 p)
  have hAz : AP z.P C_pre Freedman.BPar = AP (refP k) C_pre Freedman.BPar := AP_congr rfl C_pre Freedman.BPar
  rw [hAz] at b1 b2 b4 b6
  obtain ⟨x1, x2, x3, x4⟩ := h1 _ g1 p hp β hβ0 hβ1 hβlo
  obtain ⟨y1, y2, y3⟩ := x4 _ ht0 htS
  obtain ⟨q1, q2, q3, q4⟩ := small_parts hCp hCζ hC ht0 ht1 y2
  have hζ0 : 0 ≤ Cζ * Real.sqrt (z.H.clock s) := mul_nonneg hCζ (Real.sqrt_nonneg _)
  have hζ1 : Cζ * Real.sqrt (z.H.clock s) ≤ 1 := q1.trans (by linarith only [hβ1])
  have hw1 : 1 ≤ Cw (p + 1) := by linarith only [w1]
  have hT := fun i => tile_stage ((sched (privFam z.I) A_pass signOf s).cfg i) (p := p) rfl rfl (hslot s i) (z.I.one_le_numSlots s i false) b1 b2 b3 b4
    b5 b6 hβ0 hβq hζ0 q1 q2 y1 hτS y3
  refine ⟨hβ0, hβq, ⟨hR0, hQ, w3, hcuts, hlow, fun i => ?_, le_rfl, kerK_ge z.P hCp, fun i => (hT i).2.1, fun i => (hT i).2.2,
    (Real.exp_pos _).le, hSv1, fun x y => ?_, fun x y => ?_⟩, fun i => (hT i).1, hζ1, q4, num_le hβ0 hβ1 hζ0 q1 (xiC_nn hC ht0) q3, ?_, ?_, ?_⟩
  · -- the ball of a cascade
    refine near_le ((sched (privFam z.I) A_pass signOf s).cfg i) hR0 ?_ (p + 1)
    refine scale_near ((sched (privFam z.I) A_pass signOf s).cfg i) (B_cap := Freedman.BPar) le_rfl hτ0 hτt ?_
    rw [hτe]; exact e7
  · exact (hQ.up x y).trans (mul_le_mul_of_nonneg_left (hρW x y) hCw0)
  · exact (hρW x y).trans (le_mul_of_one_le_left (by positivity) hw1)
  · refine htS.trans ?_
    have h3 := schedTstar_pos Freedman.BPar
    rwa [inv_mul_le_iff₀ h3, mul_one] at e6
  · exact drift_le b2 b1.two (Real.exp_pos _).le x3
  · refine h2 _ g2 p z.H.L _ (Cw (p + 1)) _ _ _ _ hp (Nat.cast_nonneg _) hLe ?_ hCw0 (b2.trans x2) rfl (Nat.cast_nonneg _) ?_ ht0 htS ?_ hSv1
    · simp only [Torus3D, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
    · exact_mod_cast order_le z A_pass signOf s
    · refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h3 : cS / 4 ≤ 1 := by unfold cS; linarith [aStar_half]
      exact (mul_le_mul_of_nonneg_right h3 (by linarith)).trans_eq (one_mul _)

end

end Anderson3D.MomRun
