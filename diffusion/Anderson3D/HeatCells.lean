import Anderson3D.HeatProcessExec2
import Anderson3D.GridCells
import Anderson3D.RunRules

/-!
# Heat cells without choice

The initial cells are the greedy merging of the first dyadic mesh of `[E_lo, E_hi]` whose cells `I` satisfy
`|I| ≤ κ` and `|I| sup ‖G⁰‖ ≤ κ t^5900`.  The children at a checkpoint of tolerance `α` are the cells of the first
dyadic mesh of step at most `κ α` on which `‖G♯‖ > κ / α` somewhere.
-/

namespace Anderson3D.HeatExec

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open Anderson3D.StageTrans
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores
open Anderson3D.HeatDynamics
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open AndersonTools
open AndersonTools.Traces
open AndersonTools.Freedman
open AndersonTools.Replay

noncomputable section

/-- Test for an initial cell. -/
def InitOK {L : ℕ} [NeZero L] (D : HeatEntryData L) (u v : ℝ) : Prop :=
  v - u ≤ D.inp.κ.val ∧ ∃ C : ℝ, 0 ≤ C ∧ (v - u) * C ≤ D.inp.κ.val * D.inp.t ^ (5900 : ℕ) ∧
    ∀ E ∈ Set.Icc u v, OpNormLe (cutSchrodingerMat L D.inp.Q D.inp.y0 E)⁻¹ C

/-- Table of the initial cells. -/
def initTab {L : ℕ} [NeZero L] (D : HeatEntryData L) (M : ℕ) (i : Fin M) : Option (ℝ × ℝ × ℝ) :=
  GridCells.gcell (InitOK D) D.E_lo D.E_hi i.val

theorem initTab_spec {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatAprioriClockOK D.c_D D.C_in D.C_met D.inp.t) :
    let M_init : ℕ := Nat.ceil (D.C_in * D.inp.t ^ (-6040 : ℝ)) + 1
    (∀ idx c, initTab D M_init idx = some c →
        D.E_lo ≤ c.1 ∧ c.1 ≤ c.2.1 ∧ c.2.1 ≤ D.E_hi ∧ 0 < c.2.2 ∧ c.2.2 ≤ 1 ∧ c.2.1 - c.1 ≤ c.2.2 ∧
        (∃ C_G0 : ℝ, 0 ≤ C_G0 ∧ c.2.2 * C_G0 ≤ D.inp.t ^ (5900 : ℕ) ∧
          ∀ E ∈ Set.Icc c.1 c.2.1, OpNormLe (cutSchrodingerMat L D.inp.Q D.inp.y0 E)⁻¹ C_G0) ∧
        (∀ E ∈ Set.Icc c.1 c.2.1, ∀ E' ∈ Set.Icc c.1 c.2.1,
          OpNormLe (submat ((cutSchrodingerMat L D.inp.Q D.inp.y0 E')⁻¹ -
            (cutSchrodingerMat L D.inp.Q D.inp.y0 E)⁻¹) (qFilter D.inp.Q D.inp.A0) (qFilter D.inp.Q D.inp.A0))
            (D.inp.t ^ (5800 : ℕ)))) ∧
      (∀ E ∈ Set.Icc D.E_lo D.E_hi, ∃ idx c, initTab D M_init idx = some c ∧ E ∈ Set.Icc c.1 c.2.1) := by
  classical
  intro M_init; have ht0 := D.inp.ht_pos; have htq := ht_ok.1; have ht1 : D.inp.t ≤ 1 := htq.trans (by norm_num)
  have hD_nn : ∀ x : {w // w ∈ D.inp.Q}, 0 ≤ cutBoxD D.inp.Q D.inp.y0 x := fun x => by
    unfold cutBoxD; by_cases hx : x.1 ∈ D.inp.A0
    · exact le_trans (mul_nonneg D.hcD_pos.le ht0.le) (D.hdamp_A0 x.1 hx).1
    · rw [D.hreal_T0 x.1 x.2 hx, neg_zero]
  have hD_supp : ∀ x : {w // w ∈ D.inp.Q}, x ∉ qFilter D.inp.Q D.inp.A0 → cutBoxD D.inp.Q D.inp.y0 x = 0 := fun x hx => by
    simp [cutBoxD, D.hreal_T0 x.1 x.2 (by simpa [qFilter] using hx)]
  obtain ⟨μ, hμ_lo, hμ_hi⟩ := dissipative_spectral_resolvent_bound (cutBoxH0 D.inp.Q D.inp.y0)
    (cutBoxH0_transpose D.inp.Q D.inp.y0) (cutBoxD D.inp.Q D.inp.y0) hD_nn (qFilter D.inp.Q D.inp.A0) hD_supp
  let d_min : ℝ := (Real.exp (D.inp.t ^ (-(106 / 100 : ℝ))))⁻¹
  have hd_pos : 0 < d_min := inv_pos.mpr (Real.exp_pos _)
  have hd_le1 : d_min ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp (Real.rpow_nonneg ht0.le _))
  obtain ⟨S, hS_card, hS_mem, hS_cov⟩ := dyadic_initial_cell_partition D.E_lo D.E_hi d_min D.inp.t
    D.hE_lt.le hd_pos hd_le1 ht0 (htq.trans (by norm_num)) μ
  have hap0 : ∀ E ∈ Set.Icc D.E_lo D.E_hi,
      cutSchrodingerMat L D.inp.Q D.inp.y0 E * (cutSchrodingerMat L D.inp.Q D.inp.y0 E)⁻¹ = 1 ∧
      (cutSchrodingerMat L D.inp.Q D.inp.y0 E)⁻¹ * cutSchrodingerMat L D.inp.Q D.inp.y0 E = 1 ∧
      OpNormLe (cutSchrodingerMat L D.inp.Q D.inp.y0 E)⁻¹ (Real.exp (D.inp.t ^ (-(106 / 100 : ℝ)))) := fun E hE => by
    have h := cutBox_apriori_exp_bound D ht_ok ∅ (Finset.empty_subset _) (by simp; positivity)
      (fun _ hx => absurd hx (Finset.notMem_empty _)) false D.inp.y0 D.hy0_bd
      (fun x hxQ hxnot => D.hreal_T0 x hxQ (by simpa using hxnot))
      (fun x hx => (D.hdamp_A0 x (by simpa using hx)).1) hE
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  -- every old cell passes the test, also after shrinking
  have hold : ∀ c ∈ S, ∀ u v, c.1 ≤ u → u ≤ v → v ≤ c.2.1 → InitOK D u v := fun c hc u v hu huv hv => by
    obtain ⟨hlo, hle, hhi, hd0, hd1, hlen, hdist⟩ := hS_mem c hc
    have h6 : D.inp.t ^ (6000 : ℕ) = D.inp.t ^ (70 : ℕ) * D.inp.t ^ (30 : ℕ) * D.inp.t ^ (5900 : ℕ) := by
      rw [← pow_add, ← pow_add]
    have h7 : D.inp.t ^ (70 : ℕ) ≤ 1 / 16 := (pow_le_pow_left₀ ht0.le htq 70).trans (by norm_num)
    have h7' : D.inp.t ^ (30 : ℕ) ≤ 1 := pow_le_one₀ ht0.le ht1
    have h7'' : D.inp.t ^ (5900 : ℕ) ≤ 1 := pow_le_one₀ ht0.le ht1
    have hp1 := pow_pos ht0 70; have hp2 := pow_pos ht0 30; have hp3 := pow_pos ht0 5900
    have h8 : D.inp.t ^ (6000 : ℕ) ≤ 1 / 16 := by
      rw [h6]
      have h9 := mul_le_mul h7 h7' hp2.le (by norm_num : (0 : ℝ) ≤ 1 / 16)
      have h10 := mul_le_mul h9 h7'' hp3.le (by norm_num : (0 : ℝ) ≤ 1 / 16 * 1)
      linarith only [h10]
    have h9 : v - u ≤ D.inp.t ^ (6000 : ℕ) * c.2.2 := by linarith only [hu, hv, hlen]
    refine ⟨h9.trans ((mul_le_mul h8 hd1 hd0.le (by norm_num)).trans (by linarith only [D.inp.κ.lo])),
      4 * (D.inp.Q.card : ℝ) / c.2.2, by positivity, ?_, fun E hEp => ?_⟩
    · have h10 : (v - u) * (4 * (D.inp.Q.card : ℝ) / c.2.2) ≤ 4 * (D.inp.Q.card : ℝ) * D.inp.t ^ (6000 : ℕ) := by
        refine (mul_le_mul_of_nonneg_right h9 (by positivity)).trans (le_of_eq ?_)
        field_simp
      have h11 : (D.inp.Q.card : ℝ) * D.inp.t ^ (30 : ℕ) ≤ 1 := by
        refine (mul_le_mul_of_nonneg_right D.inp.hQ_card hp2.le).trans (le_of_eq ?_)
        rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; norm_num
      refine h10.trans ?_
      calc 4 * (D.inp.Q.card : ℝ) * D.inp.t ^ (6000 : ℕ)
          = 4 * D.inp.t ^ (70 : ℕ) * ((D.inp.Q.card : ℝ) * D.inp.t ^ (30 : ℕ)) * D.inp.t ^ (5900 : ℕ) := by rw [h6]; ring
        _ ≤ 4 * (1 / 16) * 1 * D.inp.t ^ (5900 : ℕ) := by gcongr
        _ ≤ D.inp.κ.val * D.inp.t ^ (5900 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [D.inp.κ.lo]) hp3.le
    · have hEp' : E ∈ Set.Icc c.1 c.2.1 := ⟨hu.trans hEp.1, hEp.2.trans hv⟩
      obtain ⟨hR, hL, _⟩ := hap0 E ⟨hlo.trans hEp'.1, hEp'.2.trans hhi⟩
      rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hR hL ⊢
      have hsp := (hμ_hi E ((1 / 2 : ℝ) * c.2.2) _ (by positivity) (hdist E hEp') hR hL).2
      have hce : 2 * (Fintype.card {x // x ∈ D.inp.Q} : ℝ) / ((1 / 2 : ℝ) * c.2.2) = 4 * (D.inp.Q.card : ℝ) / c.2.2 := by
        rw [Fintype.card_coe]; field_simp; ring
      exact hce ▸ hsp
  have hcov : ∀ E ∈ Set.Icc D.E_lo D.E_hi, ∃ c ∈ S, E ∈ Set.Icc c.1 c.2.1 := fun E hE => by
    obtain ⟨_, hL, hGop⟩ := hap0 E hE
    rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hL hGop
    exact hS_cov E hE (hμ_lo E _ _ (Real.exp_pos _) hGop hL)
  -- a fine mesh passes the test
  have hex : ∃ n, ∀ k < 2 ^ n, InitOK D (GridCells.pt D.E_lo D.E_hi n k) (GridCells.pt D.E_lo D.E_hi n (k + 1)) := by
    set C := Real.exp (D.inp.t ^ (-(106 / 100 : ℝ))) with hC
    have hC0 : 0 < C := Real.exp_pos _
    have hp3 := pow_pos ht0 5900
    set e := min D.inp.κ.val (D.inp.κ.val * D.inp.t ^ (5900 : ℕ) / C) with he
    have he0 : 0 < e := lt_min D.inp.κ.pos (div_pos (mul_pos D.inp.κ.pos hp3) hC0)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((D.E_hi - D.E_lo) / e) (one_lt_two : (1 : ℝ) < 2)
    have hstep : (D.E_hi - D.E_lo) / 2 ^ n ≤ e := by
      rw [div_lt_iff₀ he0] at hn; rw [div_le_iff₀ (by positivity)]; linarith only [hn]
    refine ⟨n, fun k hk => ?_⟩
    have h1 : GridCells.pt D.E_lo D.E_hi n (k + 1) - GridCells.pt D.E_lo D.E_hi n k ≤ e := by
      rw [GridCells.pt_succ]; linarith only [hstep]
    refine ⟨h1.trans (min_le_left _ _), C, hC0.le, ?_, fun E hE => (hap0 E ⟨?_, ?_⟩).2.2⟩
    · have h2 := h1.trans (min_le_right _ _)
      rwa [le_div_iff₀ hC0] at h2
    · exact ((GridCells.pt_zero D.E_lo D.E_hi n).symm.le.trans (GridCells.pt_mono D.hE_lt.le n (Nat.zero_le k))).trans hE.1
    · exact hE.2.trans ((GridCells.pt_mono D.hE_lt.le n hk).trans (GridCells.pt_top D.E_lo D.E_hi n).le)
  have hcount : 3 * (S.image fun c => c.2.1).card + 1 ≤ M_init := by
    have hS1 : (S.image fun c => c.2.1).card ≤ S.card := Finset.card_image_le
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [← Real.exp_le_exp, Real.exp_log zero_lt_two]
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith only [exp_one_bounds.2, Real.exp_pos (1 / 2), hsq]
    have hlogd : Real.log (1 / d_min) = D.inp.t ^ (-(106 / 100 : ℝ)) := by simp [d_min]
    have hKb : ((Nat.ceil (Real.log (1 / d_min) / Real.log 2) + 2 : ℕ) : ℝ) ≤ 4 * D.inp.t ^ (-(106 / 100 : ℝ)) + 5 := by
      rw [hlogd]; push_cast
      have hdiv : D.inp.t ^ (-(106 / 100 : ℝ)) / Real.log 2 ≤ 2 * D.inp.t ^ (-(106 / 100 : ℝ)) := by
        rw [div_le_iff₀ (Real.log_pos one_lt_two)]; nlinarith [Real.rpow_nonneg ht0.le (-(106 / 100 : ℝ))]
      linarith [Nat.ceil_lt_add_one (div_nonneg (Real.rpow_nonneg ht0.le (-(106 / 100 : ℝ))) (Real.log_pos one_lt_two).le)]
    have hElen : D.E_hi - D.E_lo ≤ 2 * D.C_in := by linarith [(abs_le.mp D.hE_bd.1).1, (abs_le.mp D.hE_bd.2).2]
    have ht6 : D.inp.t ^ (-6000 : ℝ) = (D.inp.t ^ (6000 : ℕ))⁻¹ := by rw [Real.rpow_neg ht0.le, show (6000 : ℝ) = ((6000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1ge : (1 : ℝ) ≤ D.inp.t ^ (-6000 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
    have hterm1 : (D.E_hi - D.E_lo) / D.inp.t ^ (6000 : ℕ) + 2 ≤ (2 * D.C_in + 2) * D.inp.t ^ (-6000 : ℝ) := by
      rw [div_eq_mul_inv, ← ht6]; nlinarith [D.hCin_ge1]
    have hterm2 : 4 / D.inp.t ^ (6000 : ℕ) + 2 ≤ 6 * D.inp.t ^ (-6000 : ℝ) := by rw [div_eq_mul_inv, ← ht6]; linarith
    have hQcard : (Fintype.card {x // x ∈ D.inp.Q} : ℝ) ≤ D.inp.t ^ (-30 : ℝ) := by simpa [Fintype.card_coe] using D.inp.hQ_card
    have h32 : D.inp.t ^ (-(106 / 100 : ℝ)) ≤ D.inp.t ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
    have h1' : (1 : ℝ) ≤ D.inp.t ^ (-2 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
    have hb1 : ((Nat.ceil (Real.log (1 / d_min) / Real.log 2) + 2 : ℕ) : ℝ) ≤ 9 * D.inp.t ^ (-2 : ℝ) := by linarith only [hKb, h32, h1']
    set z := D.inp.t ^ (-6000 : ℝ) with hz
    have hz0 : 0 < z := Real.rpow_pos_of_pos ht0 _
    have hm1 : ((Nat.ceil (Real.log (1 / d_min) / Real.log 2) + 2 : ℕ) : ℝ) * (Fintype.card {x // x ∈ D.inp.Q} : ℝ) *
        (4 / D.inp.t ^ (6000 : ℕ) + 2) ≤ 9 * D.inp.t ^ (-2 : ℝ) * D.inp.t ^ (-30 : ℝ) * (6 * z) :=
      mul_le_mul (mul_le_mul hb1 hQcard (Nat.cast_nonneg _) (by positivity)) hterm2 (by positivity) (by positivity)
    have h40 : D.inp.t ^ (-6040 : ℝ) = D.inp.t ^ (-8 : ℝ) * (D.inp.t ^ (-2 : ℝ) * D.inp.t ^ (-30 : ℝ)) * z := by
      rw [hz, ← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0]; norm_num
    have h8 : (65536 : ℝ) ≤ D.inp.t ^ (-8 : ℝ) := by
      rw [Real.rpow_neg ht0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        le_inv_comm₀ (by norm_num) (pow_pos ht0 8)]
      exact (pow_le_pow_left₀ ht0.le htq 8).trans (by norm_num)
    set y := D.inp.t ^ (-2 : ℝ) * D.inp.t ^ (-30 : ℝ) with hy
    have hy1 : 1 ≤ y := one_le_mul_of_one_le_of_one_le h1' (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num))
    have hC1 := D.hCin_ge1
    have hS_r : (3 * (S.card : ℝ) + 1) ≤ (M_init : ℝ) := by
      have hceil_le : D.C_in * D.inp.t ^ (-6040 : ℝ) + 1 ≤ (M_init : ℝ) := by
        simp only [M_init, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil (D.C_in * D.inp.t ^ (-6040 : ℝ))]
      have hyz : z ≤ y * z := le_mul_of_one_le_left hz0.le hy1
      have hyz0 : 0 < y * z := mul_pos (lt_of_lt_of_le one_pos hy1) hz0
      have hCyz : y * z ≤ D.C_in * (y * z) := le_mul_of_one_le_left hyz0.le hC1
      have hCz : D.C_in * z ≤ D.C_in * (y * z) := mul_le_mul_of_nonneg_left hyz (by linarith only [hC1])
      have h9 : 65536 * (D.C_in * (y * z)) ≤ D.C_in * D.inp.t ^ (-6040 : ℝ) := by
        rw [h40, show D.C_in * (D.inp.t ^ (-8 : ℝ) * y * z) = D.inp.t ^ (-8 : ℝ) * (D.C_in * (y * z)) by ring]
        exact mul_le_mul_of_nonneg_right h8 (by positivity)
      have hm2 : 9 * D.inp.t ^ (-2 : ℝ) * D.inp.t ^ (-30 : ℝ) * (6 * z) = 54 * (y * z) := by rw [hy]; ring
      rw [hm2] at hm1
      linarith only [hS_card, hterm1, hm1, hceil_le, h9, hCz, hCyz, hyz, hyz0]
    have hS_n : 3 * S.card + 1 ≤ M_init := by exact_mod_cast hS_r
    omega
  refine ⟨fun idx c hc => ?_, fun E hE => ?_⟩
  · obtain ⟨hlo, hlt, hhi, hρ, h1, C, hC0, hCb, hCop⟩ := GridCells.gcell_spec D.hE_lt hex hc
    have hp3 := pow_pos ht0 5900
    refine ⟨hlo, hlt.le, hhi, by rw [hρ]; exact sub_pos.2 hlt, by rw [hρ]; exact h1.trans D.inp.κ.hi, hρ.symm.le,
      ⟨C, hC0, by rw [hρ]; exact hCb.trans (D.inp.κ.mul_le hp3.le), hCop⟩, fun E hEp E' hEp' => ?_⟩
    obtain ⟨hR, hL, _⟩ := hap0 E ⟨hlo.trans hEp.1, hEp.2.trans hhi⟩
    obtain ⟨hR', hL', _⟩ := hap0 E' ⟨hlo.trans hEp'.1, hEp'.2.trans hhi⟩
    have hG0E := hCop E hEp; have hG0E' := hCop E' hEp'
    simp_rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hR hL hR' hL' hG0E hG0E' ⊢
    have hEeq : E + (E' - E) = E' := by ring
    have hsh := (resolvent_energy_shift_bound (cutBoxH0 D.inp.Q D.inp.y0) (cutBoxH0_transpose D.inp.Q D.inp.y0)
      (cutBoxD D.inp.Q D.inp.y0) hD_nn (qFilter D.inp.Q D.inp.A0) hD_supp D.hcD_pos ht0
      (fun x hx => (D.hdamp_A0 x.1 (by simpa [qFilter] using hx)).1) E (E' - E) _ _ hR hL
      (hEeq.symm ▸ hR') (hEeq.symm ▸ hL') hG0E hG0E').2.2
    refine opNormLe_mono hsh ?_
    rw [Real.sqrt_mul_self hC0]
    have hw : |E' - E| * C ≤ D.inp.t ^ (5900 : ℕ) := by
      refine (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩ : |E' - E| ≤ c.2.1 - c.1) hC0).trans
        (hCb.trans (D.inp.κ.mul_le hp3.le))
      · linarith only [hEp.2, hEp'.1]
      · linarith only [hEp.1, hEp'.2]
    have hct : 0 < (D.c_D * D.inp.t)⁻¹ := inv_pos.mpr (mul_pos D.hcD_pos ht0)
    have h100 : (D.c_D * D.inp.t)⁻¹ * D.inp.t ^ (100 : ℕ) ≤ 1 := by
      have h2 := ht_ok.2.2.2.2.2.2.2.2.2
      set q := (D.c_D * D.inp.t)⁻¹ with hq
      have h3 : D.inp.t ^ (200 : ℕ) = D.inp.t ^ (100 : ℕ) * D.inp.t ^ (100 : ℕ) := by rw [← pow_add]
      have hp := pow_pos ht0 100
      have h4 : q ^ 2 * D.inp.t ^ (200 : ℕ) ≤ (8 * D.C_in ^ 2 + 4) * max 1 (q ^ 2) * D.inp.t ^ (200 : ℕ) := by
        refine mul_le_mul_of_nonneg_right ((le_max_right 1 (q ^ 2)).trans ?_) (pow_pos ht0 200).le
        exact le_mul_of_one_le_left (by positivity) (by nlinarith only [sq_nonneg D.C_in])
      have h5 : (q * D.inp.t ^ (100 : ℕ)) ^ 2 ≤ 1 := by
        rw [mul_pow, pow_two (D.inp.t ^ (100 : ℕ)), ← h3]; linarith only [h4, h2]
      exact (sq_le_one_iff₀ (mul_pos hct hp).le).mp h5
    calc |E' - E| * C * (D.c_D * D.inp.t)⁻¹ ≤ D.inp.t ^ (5900 : ℕ) * (D.c_D * D.inp.t)⁻¹ :=
          mul_le_mul_of_nonneg_right hw hct.le
      _ = (D.c_D * D.inp.t)⁻¹ * D.inp.t ^ (100 : ℕ) * D.inp.t ^ (5800 : ℕ) := by
          rw [mul_assoc, ← pow_add, mul_comm]
      _ ≤ 1 * D.inp.t ^ (5800 : ℕ) := mul_le_mul_of_nonneg_right h100 (pow_pos ht0 5800).le
      _ = _ := one_mul _
  · obtain ⟨i, hi, c, hc, hEc⟩ := GridCells.gcell_cover D.hE_lt hex (S.image fun c => c.2.1)
      (fun u v hu huv hv hfree => by
        obtain ⟨c, hcS, hc⟩ := hcov u ⟨hu, huv.trans hv⟩
        refine hold c hcS u v hc.1 huv (not_lt.1 fun h => ?_)
        exact hfree _ (Finset.mem_image_of_mem _ hcS) ⟨hc.2, h.le⟩) hcount hE
    exact ⟨⟨i, hi⟩, c, hc, hEc⟩

/-- Failing child cell: `‖G‖ > κ / α` somewhere. -/
def ChildBad {L : ℕ} [NeZero L] (D : HeatEntryData L) (y : Torus3D L → ℂ) (α u v : ℝ) : Prop :=
  ∃ E ∈ Set.Icc u v, ¬ OpNormLe (cutSchrodingerMat L D.inp.Q y E)⁻¹ (D.inp.κ.val / α)

/-- First dyadic level of step at most `κ α`. -/
def childLev (kf : Factor) (a b α : ℝ) : ℕ := GridCells.lev fun n => b - a ≤ kf.val * α * 2 ^ n

/-- Table of the children, slot `0` empty. -/
def childTab {L : ℕ} [NeZero L] (D : HeatEntryData L) (y : Torus3D L → ℂ) (a b α : ℝ) (M : ℕ) (i : Fin M) :
    Option (ℝ × ℝ) :=
  GridCells.bcell (ChildBad D y α) a b (childLev D.inp.κ a b α) i.val

theorem childTab_spec {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatAprioriClockOK D.c_D D.C_in D.C_met D.inp.t)
    (T_ext : Finset (Torus3D L)) (hT_sub : T_ext ⊆ D.extCoords)
    (hT_card : (T_ext.card : ℝ) ≤ D.inp.t ^ (-(1 + ehPar)))
    (hT_loc : ∀ x ∈ T_ext, ∃ b ∈ D.inp.B, (torusL1Dist L x b : ℝ) ≤ D.inp.t ^ (-4 : ℝ))
    (y_sharp : Torus3D L → ℂ)
    (hy_bd : ∀ x ∈ D.inp.Q, ‖y_sharp x‖ ≤ D.C_in)
    (hreal : ∀ x ∈ D.inp.Q, x ∉ D.inp.A0 \ (D.inp.B ∪ T_ext) → (y_sharp x).im = 0)
    (hdamp : ∀ x ∈ D.inp.A0 \ (D.inp.B ∪ T_ext), D.c_D * D.inp.t ≤ -(y_sharp x).im)
    {a b α : ℝ} (ha : D.E_lo ≤ a) (hab : a ≤ b) (hb : b ≤ D.E_hi) (hα : 0 < α) :
    let M_child : ℕ := Nat.ceil (4 * D.inp.t ^ (-80 : ℝ)) + 1
    childTab D y_sharp a b α M_child ⟨0, Nat.succ_pos _⟩ = none ∧
      (∀ idx p, childTab D y_sharp a b α M_child idx = some p → a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ p.2 - p.1 ≤ α) ∧
      (∀ E ∈ Set.Icc a b, (∀ idx p, childTab D y_sharp a b α M_child idx = some p → E ∉ Set.Icc p.1 p.2) →
        OpNormLe (cutSchrodingerMat L D.inp.Q y_sharp E)⁻¹ α⁻¹) := by
  classical
  intro M_child; have ht0 := D.inp.ht_pos; have ht1 : D.inp.t ≤ 1 := ht_ok.1.trans (by norm_num)
  let R := D.inp.A0 \ (D.inp.B ∪ T_ext)
  have hD_nn : ∀ x : {w // w ∈ D.inp.Q}, 0 ≤ cutBoxD D.inp.Q y_sharp x := fun x => by
    unfold cutBoxD; by_cases hx : x.1 ∈ R
    · exact le_trans (mul_nonneg D.hcD_pos.le ht0.le) (hdamp x.1 hx)
    · rw [hreal x.1 x.2 hx, neg_zero]
  have hD_supp : ∀ x : {w // w ∈ D.inp.Q}, x ∉ qFilter D.inp.Q R → cutBoxD D.inp.Q y_sharp x = 0 := fun x hx => by
    have hnr : x.1 ∉ R := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    unfold cutBoxD; rw [hreal x.1 x.2 hnr, neg_zero]
  obtain ⟨μs, _, hμs_hi⟩ := dissipative_spectral_resolvent_bound (cutBoxH0 D.inp.Q y_sharp)
    (cutBoxH0_transpose D.inp.Q y_sharp) (cutBoxD D.inp.Q y_sharp) hD_nn (qFilter D.inp.Q R) hD_supp
  have hκα : 0 < D.inp.κ.val * α := mul_pos D.inp.κ.pos hα
  have hex : ∃ n : ℕ, b - a ≤ D.inp.κ.val * α * 2 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b - a) / (D.inp.κ.val * α)) (one_lt_two : (1 : ℝ) < 2)
    exact ⟨n, by rw [div_lt_iff₀ hκα] at hn; linarith only [hn]⟩
  have hlev : b - a ≤ D.inp.κ.val * α * 2 ^ childLev D.inp.κ a b α := GridCells.lev_spec hex
  have hinv : D.inp.κ.val / α ≤ α⁻¹ := by
    rw [div_eq_mul_inv]; exact D.inp.κ.mul_le (inv_pos.2 hα).le
  -- a failing cell is close to an eigenvalue
  set r : ℝ := 2 * ((Fintype.card {x // x ∈ D.inp.Q} : ℝ) + 1) * α / D.inp.κ.val with hr
  have hr0 : 0 < r := div_pos (by positivity) D.inp.κ.pos
  have hbad : ∀ u v, (a ≤ u ∧ v ≤ b) → ChildBad D y_sharp α u v → ∃ E ∈ Set.Icc u v, ∃ i, |(μs i).re - E| < r := by
    rintro u v ⟨hu, hv⟩ ⟨E, hE, hnot⟩
    refine ⟨E, hE, ?_⟩
    by_contra hno
    push Not at hno
    refine hnot ?_
    have hap := cutBox_apriori_exp_bound D ht_ok T_ext hT_sub hT_card hT_loc true y_sharp hy_bd hreal hdamp
      ⟨ha.trans (hu.trans hE.1), (hE.2.trans hv).trans hb⟩
    have hR := hap.1; have hL := hap.2.1; rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hR hL
    have hsp := (hμs_hi E r _ hr0 (fun i => (hno i).trans (by
      have h1 := Complex.abs_re_le_norm (μs i - (E : ℂ))
      rwa [Complex.sub_re, Complex.ofReal_re] at h1)) hR hL).2
    rw [cutSchrodingerMat_eq_shiftedDissipativeOp]
    refine opNormLe_mono hsp ?_
    rw [hr, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hα]
    have h2 : (0 : ℝ) ≤ Fintype.card {x // x ∈ D.inp.Q} := Nat.cast_nonneg _
    nlinarith only [mul_pos D.inp.κ.pos hα, h2]
  have hlen : (GridCells.badIdx (ChildBad D y_sharp α) a b (childLev D.inp.κ a b α)).length < M_child := by
    have h1ge : (1 : ℝ) ≤ D.inp.t ^ (-30 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
    have hQcard : (Fintype.card {x // x ∈ D.inp.Q} : ℝ) ≤ D.inp.t ^ (-30 : ℝ) := by simpa [Fintype.card_coe] using D.inp.hQ_card
    have h80 : D.inp.t ^ (-80 : ℝ) = D.inp.t ^ (-20 : ℝ) * (D.inp.t ^ (-30 : ℝ) * D.inp.t ^ (-30 : ℝ)) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; norm_num
    have h20 : (4 : ℝ) ^ (20 : ℕ) ≤ D.inp.t ^ (-20 : ℝ) := by
      rw [Real.rpow_neg ht0.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        le_inv_comm₀ (by positivity) (pow_pos ht0 20)]
      exact (pow_le_pow_left₀ ht0.le ht_ok.1 20).trans (by norm_num)
    set T := D.inp.t ^ (-30 : ℝ) with hT
    have hTT : T ≤ T * T := le_mul_of_one_le_left (by linarith only [h1ge]) h1ge
    have hbig : 22 * (T * T) ≤ 4 * D.inp.t ^ (-80 : ℝ) := by
      rw [h80]
      have := mul_le_mul_of_nonneg_right h20 (by linarith only [h1ge, hTT] : 0 ≤ T * T)
      linarith only [this, hTT, h1ge]
    refine Nat.lt_succ_of_le ?_
    suffices h : ((GridCells.badIdx (ChildBad D y_sharp α) a b (childLev D.inp.κ a b α)).length : ℝ) ≤ 4 * D.inp.t ^ (-80 : ℝ) by
      exact_mod_cast h.trans (Nat.le_ceil _)
    rcases Nat.eq_zero_or_pos (childLev D.inp.κ a b α) with h0 | h0
    · have h2 : (GridCells.badIdx (ChildBad D y_sharp α) a b (childLev D.inp.κ a b α)).length ≤ 1 := by
        refine (List.length_filter_le _ _).trans ?_
        rw [List.length_range, h0, pow_zero]
      have h3 : ((GridCells.badIdx (ChildBad D y_sharp α) a b (childLev D.inp.κ a b α)).length : ℝ) ≤ 1 := by exact_mod_cast h2
      linarith only [h3, hbig, hTT, h1ge]
    · have h2 := GridCells.lev_min hex (k := childLev D.inp.κ a b α - 1) (Nat.sub_lt h0 Nat.one_pos)
      rw [not_le] at h2
      have h3 : (2 : ℝ) ^ childLev D.inp.κ a b α = 2 * 2 ^ (childLev D.inp.κ a b α - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel h0, pow_succ, mul_comm]
      have hablt : a < b := by linarith only [h2, mul_pos hκα (pow_pos (zero_lt_two' ℝ) (childLev D.inp.κ a b α - 1))]
      have hd : D.inp.κ.val * α / 2 ≤ (b - a) / 2 ^ childLev D.inp.κ a b α := by
        rw [le_div_iff₀ (by positivity), h3]; linarith only [h2]
      have h4 := GridCells.badIdx_length (B := fun u v => (a ≤ u ∧ v ≤ b) ∧ ChildBad D y_sharp α u v)
        (n := childLev D.inp.κ a b α) (fun i => (μs i).re) hr0 hablt fun u v h => hbad u v h.1 h.2
      have h5 : GridCells.badIdx (fun u v => (a ≤ u ∧ v ≤ b) ∧ ChildBad D y_sharp α u v) a b (childLev D.inp.κ a b α) =
          GridCells.badIdx (ChildBad D y_sharp α) a b (childLev D.inp.κ a b α) := by
        unfold GridCells.badIdx
        refine List.filter_congr fun k hk => ?_
        rw [decide_eq_decide]
        refine and_iff_right ⟨?_, ?_⟩
        · exact (GridCells.pt_zero a b _).symm.le.trans (GridCells.pt_mono hab _ (Nat.zero_le k))
        · exact (GridCells.pt_mono hab _ (List.mem_range.1 hk)).trans (GridCells.pt_top a b _).le
      rw [h5] at h4
      have h6 : 2 * r / ((b - a) / 2 ^ childLev D.inp.κ a b α) ≤ 10 * ((Fintype.card {x // x ∈ D.inp.Q} : ℝ) + 1) := by
        have h7 : 2 * r ≤ 10 * ((Fintype.card {x // x ∈ D.inp.Q} : ℝ) + 1) * (D.inp.κ.val * α / 2) := by
          rw [hr, ← mul_div_assoc, div_le_iff₀ D.inp.κ.pos]
          have h8 : (4 : ℝ) ≤ 5 * (D.inp.κ.val * D.inp.κ.val) := by nlinarith only [D.inp.κ.lo]
          have h9 : 0 ≤ ((Fintype.card {x // x ∈ D.inp.Q} : ℝ) + 1) * α := by positivity
          nlinarith only [mul_le_mul_of_nonneg_right h8 h9]
        rw [div_le_iff₀ (div_pos (sub_pos.2 hablt) (by positivity))]
        exact h7.trans (mul_le_mul_of_nonneg_left hd (by positivity))
      refine h4.trans (le_trans ?_ hbig)
      calc (Fintype.card {x // x ∈ D.inp.Q} : ℝ) * (2 * r / ((b - a) / 2 ^ childLev D.inp.κ a b α) + 2)
          ≤ T * (10 * (T + 1) + 2) := by
            refine mul_le_mul hQcard (by linarith only [h6, hQcard]) ?_ (by linarith only [h1ge])
            exact add_nonneg (div_nonneg (by positivity) (div_pos (sub_pos.2 hablt) (by positivity)).le) zero_le_two
        _ ≤ 22 * (T * T) := by nlinarith only [hTT]
  refine ⟨rfl, fun idx p hp => ?_, fun E hE hout => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := GridCells.bcell_spec hab hp
    refine ⟨h1, h2, h3, ?_⟩
    rw [h4, div_le_iff₀ (by positivity)]
    exact hlev.trans (mul_le_mul_of_nonneg_right (D.inp.κ.mul_le hα.le) (by positivity))
  · obtain ⟨u, v, h1, h2⟩ := GridCells.bcell_out hlen hE fun i hi p hp => hout ⟨i, hi⟩ p hp
    have h3 : OpNormLe (cutSchrodingerMat L D.inp.Q y_sharp E)⁻¹ (D.inp.κ.val / α) := by
      by_contra h; exact h2 ⟨E, h1, h⟩
    exact opNormLe_mono h3 hinv

end

end Anderson3D.HeatExec
