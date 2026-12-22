import Anderson3D.GapCFormFinal
import Anderson3D.GapCRowCore

/-!
# Part C, commit core, part 1: the form fields with constants fixed before `σ`

`ParEq P₀ P`: all numeric parameters of `P` used by the commit agree with those of `P₀`; the disorder
`σ`, the horizon and the stage are free. `commit_forms_unif`, `commit_core_unif` are
`GapCForm.commit_forms_rows`, `GapCForm.commit_core_forms` with constants and clock threshold chosen
from `P₀`, for every `P` with `ParEq P₀ P`.
-/

namespace Anderson3D.GapCCore

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapCLegal
open Anderson3D.StageTrans Anderson3D.GapALegal Anderson3D.GapCRow Anderson3D.GapCForm
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Stage0Discharge Anderson3D.Multiscale
open AndersonTools

noncomputable section

/-- `P` and `P₀` have the same numeric parameters; `σ` is free. -/
structure ParEq (P₀ P : ScaleParams) : Prop extends NumEq P₀ P where
  u : P.u = P₀.u
  v : P.v = P₀.v
  q : P.q = P₀.q
  c_κ : P.c_κ = P₀.c_κ
  C_κ : P.C_κ = P₀.C_κ
  c_ell : P.c_ell = P₀.c_ell
  c_broad : P.c_broad = P₀.c_broad
  C_broad : P.C_broad = P₀.C_broad
  C_sharp : P.C_sharp = P₀.C_sharp

/-- `commitEps_le` with constants from `P₀`. -/
theorem commitEps_unif (P₀ : ScaleParams) {C_H : ℝ} (hCH : 0 ≤ C_H) :
    ∃ C : ℝ, 0 < C ∧ ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ P : ScaleParams, ParEq P₀ P →
    ∀ t t0 : ℝ, 0 < t → t ≤ t₁ → 0 < t0 → t0 ≤ 1 →
      commitEps P (e3 P C_H t t0) (e4 P t t0) ≤ C * t ^ (Freedman.sPar / 2) := by
  obtain ⟨C, hC, t₁, ht₁, h⟩ := commitEps_le P₀ hCH
  refine ⟨C, hC, t₁, ht₁, fun P N t t0 a b c d => ?_⟩
  have e : commitEps P (e3 P C_H t t0) (e4 P t t0) =
      commitEps P₀ (e3 P₀ C_H t t0) (e4 P₀ t t0) := by
    simp only [commitEps, e3, e4, wardW, N.c_r, N.C_r, N.c_A, N.C_met, N.c_broad, N.C_broad]
  rw [e]; exact h t t0 a b c d

/-- `commit_forms_rows` with constants from `P₀`. -/
theorem commit_forms_unif (P₀ : ScaleParams) {C_out : ℝ} (hCo : 0 ≤ C_out) :
    ∃ C : ℝ, 0 < C ∧ ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ P : ScaleParams, ParEq P₀ P → ∀ (H : HorizonConfig P) (η : Torus3D H.L → Bool)
      (st : GlobalStageState H.L) (V F : Finset (Torus3D H.L)) (leaf : Torus3D H.L → Prop),
      CommitRows P H η st V F leaf C_out → (cst P.σ η st V F).activeSet.Nonempty → st.t ≤ t₁ →
      ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ C * st.t ^ (Freedman.sPar / 2) ∧ ε ≤ 1 / 4 ∧
        ∀ (Bf : StageBuffers P H) (_ : StageBuffersOrd Bf) (k : ℕ) (_ : BufferedLegal P H Bf k η st)
          (D_mid C_mid : ℝ) (_ : SharpMid st D_mid C_mid),
          (∀ z : {i // i ∈ (cst P.σ η st V F).activeSet} → ℂ, (∑ i, z i = 0) →
            (1 + ε)⁻¹ * Bf.c_broad k * (Traces.vecNormSq z + st.t0 * st.t *
              TrialUpdates.torusInvLap H.L ((cst P.σ η st V F).zeroPadActive z)) ≤
                (cst P.σ η st V F).activeInvForm z ∧
            (cst P.σ η st V F).activeInvForm z ≤ (1 - ε)⁻¹ * Bf.C_broad k *
              (Traces.vecNormSq z + st.t0 * st.t *
                TrialUpdates.torusInvLap H.L ((cst P.σ η st V F).zeroPadActive z))) ∧
          SharpMid (cst P.σ η st V F) ((1 - ε)⁻¹ * D_mid) ((1 - ε)⁻¹ * C_mid) := by
  have hloc := locC_nonneg hCo
  have hrC : 0 ≤ rowC C_out := by unfold rowC; positivity
  obtain ⟨C, hC, t₁, ht₁, hmain⟩ := commitEps_unif P₀ hrC
  have hs2 : 0 < Freedman.sPar / 2 := by unfold Freedman.sPar; norm_num
  refine ⟨C, hC, min t₁ (min (min (1 / 100) (12 / P₀.c_r)) ((1 / (4 * C)) ^ (Freedman.sPar / 2)⁻¹)),
    by have := P₀.hcr_pos; positivity,
    fun P N H η st V F leaf R hne htle => ?_⟩
  have ht := R.t_pos
  have hta : st.t ≤ t₁ := htle.trans (min_le_left _ _)
  have htb : st.t ≤ 1 / 100 := htle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have htd : st.t ≤ 12 / P.c_r := by
    rw [N.c_r]; exact htle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have htc : st.t ≤ (1 / (4 * C)) ^ (Freedman.sPar / 2)⁻¹ :=
    htle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht1 : st.t ≤ 1 := by linarith
  have hleg := R.leg
  have ht0 : 0 < st.t0 := hleg.t0_eq ▸ H.clock_pos 0
  have ht01 : st.t0 ≤ 1 := hleg.t0_eq ▸ H.ht0_le1
  obtain ⟨hinv1, hinv2, -⟩ := R.decay_post
  set u : ℝ := st.t⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr ht
  have hu1 : 100 ≤ u := by
    have := one_div_le_one_div_of_le ht htb
    rw [one_div_one_div, one_div] at this; exact this
  have hRle := cubeR_le ht ht1
  rw [← hu] at hRle
  have hpw : ∀ n : ℕ, st.t ^ (-(n : ℝ)) = u ^ n := fun n => by
    rw [Real.rpow_neg ht.le, Real.rpow_natCast, hu, inv_pow]
  have hp8 : st.t ^ (-(8 : ℝ)) = u ^ 8 := by simpa using hpw 8
  have hp5 : st.t ^ (-5 : ℝ) = u ^ 5 := by simpa using hpw 5
  have hu4 : 0 < u ^ 4 := by positivity
  have h5 : 18 * (cubeR st.t : ℝ) ≤ u ^ 5 := by
    calc _ ≤ 36 * u ^ 4 := by linarith
      _ ≤ u * u ^ 4 := mul_le_mul_of_nonneg_right (by linarith) hu4.le
      _ = _ := by ring
  have h8 : 18 * (cubeR st.t : ℝ) < 1 / 2 * st.t ^ (-(8 : ℝ)) := by
    rw [hp8]
    have h1 : (100 : ℝ) * u ^ 5 ≤ u ^ 8 := by
      calc (100 : ℝ) * u ^ 5 ≤ u ^ 3 * u ^ 5 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith [mul_le_mul hu1 hu1 (by norm_num) hu0.le]
        _ = _ := by ring
    have h2 : 0 < u ^ 5 := by positivity
    linarith
  have hL6 : 6 * cubeR st.t < H.L := by
    have h1 : st.t ^ (-(20 : ℝ)) ≤ (H.L : ℝ) := by
      have hm : H.clock H.m ≤ st.t := by
        rw [hleg.t_eq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le hleg.stage_le)
          (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)
      refine le_trans ?_ H.hL_ge_tm20
      exact Real.rpow_le_rpow_of_nonpos (H.clock_pos _) hm (by norm_num)
    have h2 : st.t ^ (-(20 : ℝ)) = u ^ 20 := by simpa using hpw 20
    rw [h2] at h1
    have h3 : u ^ 5 ≤ u ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : (1 : ℝ) ≤ cubeR st.t := by exact_mod_cast cubeR_pos ht
    have : 6 * (cubeR st.t : ℝ) < H.L := by linarith
    exact_mod_cast this
  have hn0 : 0 ≤ 2 * st.t ^ (-(1 + Freedman.ehPar)) := mul_nonneg zero_le_two (Real.rpow_nonneg ht.le _)
  have hcr := P.hcr_pos
  have h12 : st.t * P.c_r ≤ 12 := by rwa [le_div_iff₀ hcr] at htd
  have D := commit_edgeData hleg V F h12 ⟨hinv1, hinv2⟩ R.met (R := cubeR st.t) hn0
    (fun S hS => count_cube R.rule ht R.t_le4 h8 S hS)
    (m₁ := rowC C_out * st.t ^ Freedman.sPar)
    (n₁ := rowC C_out * st.t ^ (-(1 + Freedman.deltaPar / 2)))
    (fun i hi => (R.h1_row_sq hi).trans (mul_le_mul_of_nonneg_right (by unfold rowC; linarith)
      (Real.rpow_nonneg ht.le _)))
    (fun S hS => by
      have h := R.h2_cube_sq S fun x hx y hy => by
        rw [hp5]; refine le_trans ?_ h5; exact_mod_cast hS x hx y hy
      rwa [show (1 / 2 : ℝ) * Freedman.deltaPar = Freedman.deltaPar / 2 by ring] at h)
  have he := hmain P N st.t st.t0 ht hta ht0 ht01
  have hK0 : 0 ≤ P.C_r ^ 2 * (st.t * decG st.t P.c_r (P.C_met * st.t ^ (-(103 / 100 : ℝ))) ^ 2) := by
    positivity
  have hc0 : 0 < st.t * P.c_r / 24 := by positivity
  have hW := wardW_nonneg P
  have hMa : 0 ≤ P.C_r ^ 2 * (Real.sqrt (2 * st.t ^ (-(1 + Freedman.ehPar)) *
      ((3 / 4 : ℝ) * st.t ^ (1 + Freedman.deltaPar))) / P.c_A ^ 2 +
      st.t * decG st.t P.c_r (P.C_met * st.t ^ (-(103 / 100 : ℝ))) ^ 2 *
        expT (st.t * P.c_r / 24) (cubeR st.t)) := by
    have := expT_nonneg hc0 (cubeR st.t); positivity
  have hM3 : 0 ≤ P.C_r ^ 2 * (rowC C_out * st.t ^ Freedman.sPar) := by positivity
  have hN3 : 0 ≤ P.C_r ^ 2 * (rowC C_out * st.t ^ (-(1 + Freedman.deltaPar / 2))) := by positivity
  have hq : C * st.t ^ (Freedman.sPar / 2) ≤ 1 / 4 := by
    have h1 := Real.rpow_le_rpow ht.le htc hs2.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hs2.ne', Real.rpow_one] at h1
    calc _ ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = _ := by field_simp
  have he0 : 0 ≤ commitEps P (e3 P (rowC C_out) st.t st.t0) (e4 P st.t st.t0) := by
    have hb : 0 ≤ st.t0 * st.t := by positivity
    have h3 := edgeC_nonneg hM3 hN3 (by positivity : (0 : ℝ) ≤
      4 * (P.C_r ^ 2 * (st.t * decG st.t P.c_r (P.C_met * st.t ^ (-(103 / 100 : ℝ))) ^ 2))) hc0 (cubeR st.t)
    have h4 := edgeC_nonneg (by positivity : 0 ≤ P.C_r ^ 2 * wardW P)
      (by positivity : 0 ≤ 2 * (2 * st.t ^ (-(1 + Freedman.ehPar))) * (P.C_r ^ 2 * wardW P)) hK0 hc0
      (cubeR st.t)
    have hCb : 0 < P.C_broad := P.hcbroad_pos.trans_le P.hcbroad_le
    unfold commitEps e3 e4 eps3 eps4
    positivity
  refine ⟨_, he0, he, he.trans hq, fun Bf hO k hb D_mid C_mid hsharp => ?_⟩
  exact commit_forms hO hb hsharp V F hne D (cubeR_pos ht) hL6 (by positivity) hMa hn0 hK0 hM3 hN3
    (by positivity) hc0 ((he.trans hq).trans_lt (by norm_num))

/-- `commit_core_forms` with constants from `P₀`. The shifted cap is left out (`CommitRows.nonForm`). -/
theorem commit_core_unif (P₀ : ScaleParams) {C_out C₁ : ℝ} (hCo : 0 ≤ C_out) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ C₁' : ℝ, 0 < C₁' ∧ ∃ t₁ : ℝ, 0 < t₁ ∧
    ∀ (P : ScaleParams) (_ : ParEq P₀ P) (H : HorizonConfig P) (I : Buf0.Incl P) (π : Buf0.Par) (s : ℕ) (η : Torus3D H.L → Bool)
      (st : GlobalStageState H.L) (V F : Finset (Torus3D H.L)) (leaf : Torus3D H.L → Prop),
      H.clock s ≤ t₁ → CommitRows P H η st V F leaf C_out →
      H.L ^ 3 ≤ 2 * (cst P.σ η st V F).activeSet.card →
      BufferedLegal P H (Buf0.BfMid P H I π) (s + 1) η st → midRoom P H π C₁ (s + 1) η st →
      ∃ ε c_b C_b D C_sh : ℝ, 0 ≤ ε ∧ ε ≤ C * H.clock s ^ (Freedman.sPar / 2) ∧ 0 < c_b ∧
        (∀ u : {x // x ∈ (cst P.σ η st V F).activeSet} → ℂ, (∑ i, u i = 0) →
          c_b * (Traces.vecNormSq u + st.t0 * st.t *
            TrialUpdates.torusInvLap H.L ((cst P.σ η st V F).zeroPadActive u)) ≤
              (cst P.σ η st V F).activeInvForm u ∧
          (cst P.σ η st V F).activeInvForm u ≤ C_b * (Traces.vecNormSq u + st.t0 * st.t *
            TrialUpdates.torusInvLap H.L ((cst P.σ η st V F).zeroPadActive u))) ∧
        (∀ u : {x // x ∈ (cst P.σ η st V F).activeSet} → ℂ, (∑ i, u i = 0) →
          (cst P.σ η st V F).activeInvForm u ≤
            D * (∑ i : {x // x ∈ (cst P.σ η st V F).activeSet},
              ((cst P.σ η st V F).siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2) +
            C_sh * st.t * TrialUpdates.torusInvLap H.L ((cst P.σ η st V F).zeroPadActive u)) ∧
        0 ≤ D ∧ D ≤ 2 * (2 + C₁) ∧
        D ≤ 1 + P.q * H.clock s ^ Freedman.kPar + C₁' * H.clock s ^ (Freedman.aStarPar / 2) ∧
        FormMargins P H I π s ε c_b C_b C_sh := by
  obtain ⟨Ca, hCa, t₁, ht₁, hforms⟩ := commit_forms_unif P₀ hCo
  refine ⟨Ca, hCa, C₁ + 2 * Ca * (2 + C₁), by positivity, t₁, ht₁,
    fun P N H I π s η st V F leaf hcl R hfrac hb hroom => ?_⟩
  have hts := H.clock_pos s
  have hts1 : H.clock s ≤ 1 := (GapC.clock_le_zero H s).trans H.ht0_le1
  have hst : st.t = P.q * H.clock s := by rw [hb.legal.t_eq, hb.stage_eq, H.clock_succ]
  have hst1 : st.t ≤ H.clock s := by
    rw [hst]; exact mul_le_of_le_one_left hts.le P.hq_lt1.le
  have ht := R.t_pos
  have hne : (cst P.σ η st V F).activeSet.Nonempty := by
    rw [← Finset.card_pos]
    have : 0 < H.L ^ 3 := pow_pos (by have := H.hL_ge8; omega) 3
    omega
  obtain ⟨ε, he0, he, he4, h⟩ := hforms P N H η st V F leaf R hne (hst1.trans hcl)
  obtain ⟨hbr, hsh⟩ := h (Buf0.BfMid P H I π) (Buf0.BfMid_ord P H I π) (s + 1) hb _ _ hroom.sharp
  have hs2 : 0 ≤ Freedman.sPar / 2 := by unfold Freedman.sPar; norm_num
  have hx : st.t ^ (Freedman.sPar / 2) ≤ H.clock s ^ (Freedman.sPar / 2) :=
    Real.rpow_le_rpow ht.le hst1 hs2
  have hx0 : 0 ≤ H.clock s ^ (Freedman.sPar / 2) := Real.rpow_nonneg hts.le _
  have he' : ε ≤ Ca * H.clock s ^ (Freedman.sPar / 2) :=
    he.trans (mul_le_mul_of_nonneg_left hx hCa.le)
  have hcb0 : 0 < (Buf0.BfMid P H I π).c_broad (s + 1) :=
    P.hcbroad_pos.trans_le ((Buf0.BfMid P H I π).hc_broad _)
  have hcbC : (Buf0.BfMid P H I π).c_broad (s + 1) ≤ (Buf0.BfMid P H I π).C_broad (s + 1) :=
    (Buf0.BfMid_ord P H I π).broad_le _
  have hCbP := (Buf0.BfMid P H I π).hC_broad (s + 1)
  have h1e : 0 < 1 - ε := by linarith
  set y : ℝ := H.clock s ^ (Freedman.aStarPar / 2) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hts.le _
  have hy1 : y ≤ 1 := Real.rpow_le_one hts.le hts1 (by
    unfold Freedman.aStarPar Freedman.sPar; norm_num)
  have hxy : H.clock s ^ (Freedman.sPar / 2) ≤ y :=
    Real.rpow_le_rpow_of_exponent_ge hts hts1 (by
      unfold Freedman.aStarPar Freedman.sPar; norm_num)
  have hk0 : 0 ≤ P.q * H.clock s ^ Freedman.kPar :=
    mul_nonneg P.hq0.le (Real.rpow_nonneg hts.le _)
  have hk1 : P.q * H.clock s ^ Freedman.kPar ≤ 1 :=
    (mul_le_of_le_one_left (Real.rpow_nonneg hts.le _) P.hq_lt1.le).trans
      (Real.rpow_le_one hts.le hts1 (by
        unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num))
  have hdM : dMid P H C₁ (s + 1) = 1 + P.q * H.clock s ^ Freedman.kPar + C₁ * y := rfl
  have hCy : C₁ * y ≤ C₁ := mul_le_of_le_one_right hC₁ hy1
  have hCy0 : 0 ≤ C₁ * y := mul_nonneg hC₁ hy0
  have hd0 : 0 ≤ dMid P H C₁ (s + 1) := by rw [hdM]; linarith
  have hd2 : dMid P H C₁ (s + 1) ≤ 2 + C₁ := by rw [hdM]; linarith
  have hinv : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by
    rw [inv_le_iff_one_le_mul₀ h1e]
    nlinarith [mul_nonneg he0 (sub_nonneg.2 he4)]
  have hD : (1 - ε)⁻¹ * dMid P H C₁ (s + 1) ≤
      dMid P H C₁ (s + 1) + 2 * ε * (2 + C₁) := by
    calc _ ≤ (1 + 2 * ε) * dMid P H C₁ (s + 1) := mul_le_mul_of_nonneg_right hinv hd0
      _ = dMid P H C₁ (s + 1) + 2 * ε * dMid P H C₁ (s + 1) := by ring
      _ ≤ _ := by gcongr
  have hs0 := stage0Csharp_pos (bandDelta_pos P.hu_gt P.hv_lt)
  have hcs0 : 0 ≤ csMid P π (s + 1) :=
    hs0.le.trans (Buf0.le_lin_up I.hCsharp (π.mid.pos _).le)
  have hcs1 : csMid P π (s + 1) ≤ P.C_sharp := Buf0.lin_le_up I.hCsharp (π.mid.le_one _)
  refine ⟨ε, _, _, _, _, he0, ?_, ?_, hbr, hsh, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · exact he'
  · positivity
  · positivity
  · refine hD.trans ?_
    have : 2 * ε * (2 + C₁) ≤ 2 * (1 / 4) * (2 + C₁) := by gcongr
    linarith
  · refine hD.trans ?_
    have h2 : 2 * ε * (2 + C₁) ≤ 2 * (Ca * y) * (2 + C₁) := by
      have := he'.trans (mul_le_mul_of_nonneg_left hxy hCa.le)
      gcongr
    rw [hdM]
    calc _ ≤ 1 + P.q * H.clock s ^ Freedman.kPar + C₁ * y + 2 * (Ca * y) * (2 + C₁) := by linarith
      _ = _ := by ring
  · intro e ε₀ h0 h4 hR hle
    have hs : 0 ≤ 2 * (e + ε) := by linarith
    refine ⟨room_down h0 he0 hcb0.le hR.commit.c_broad ?_,
      room_up h0 he0 h4 he4 (hcb0.le.trans hcbC) hR.commit.C_broad
        ((mul_le_mul_of_nonneg_left hCbP hs).trans hle)⟩
    have h2 := mul_le_mul_of_nonneg_left (hcbC.trans hCbP) hs
    have h3 : 0 ≤ (e + ε) * (Buf0.BfMid P H I π).c_broad (s + 1) :=
      mul_nonneg (by linarith) hcb0.le
    linarith
  · intro e ε₀ h0 h4 hε₀ hR hle
    exact room_up h0 he0 h4 he4 hcs0 (cs_rooms hε₀ hR).2
      ((mul_le_mul_of_nonneg_left hcs1 (by linarith)).trans hle)

end

end Anderson3D.GapCCore
