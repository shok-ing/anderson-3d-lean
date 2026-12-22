import Anderson3D.GapCFormNum
import Anderson3D.GapCRowCommit

/-!
# Part C: at most one group per cube, and the commit error from the row data

* `count_cube`: a set of `ℓ¹` diameter `< t^{-8}/2` meets at most one installed group, so it contains
  at most `2 t^{-(1+e_h)}` deleted sites.
* `commit_forms_rows`: for the standing data `CommitRows` (all local heat facts enter there), the
  committed state has comparison form `(A)` and the sharp form with factors `(1 ± ε)^{±1}`,
  `ε ≤ C t^{s/2}`; `C` and the clock threshold depend only on `P` and `C_out`.
* `commit_shifted_rows`: the shifted cap grows by at most `C t^{s/2}`.
-/

namespace Anderson3D.GapCForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapCLegal
open Anderson3D.StageTrans Anderson3D.GapALegal Anderson3D.GapCRow
open AndersonTools

noncomputable section

/-- **At most one group per cube.** -/
theorem count_cube {L : ℕ} [NeZero L] {st : GlobalStageState L} {V F : Finset (Torus3D L)}
    {leaf : Torus3D L → Prop} (Q : GapC.ClearingRule st V F leaf) (ht : 0 < st.t)
    (ht4 : st.t ≤ 1 / 4) {σ : ℝ} {η : Torus3D L → Bool} {R : ℕ}
    (hR : 18 * (R : ℝ) < 1 / 2 * st.t ^ (-(8 : ℝ))) (S : Finset (Torus3D L)) (hS : SmallDiam R S) :
    (((st.activeSet \ (applySimultaneousCommit st σ η V F).activeSet) ∩ S).card : ℝ) ≤
      2 * st.t ^ (-(1 + Freedman.ehPar)) := by
  classical
  have hV : ∀ x ∈ (st.activeSet \ (applySimultaneousCommit st σ η V F).activeSet) ∩ S,
      x ∈ V ∧ x ∈ S := fun x hx => by
    rw [applySimultaneousCommit_activeSet, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_sdiff] at hx
    exact ⟨by by_contra h; exact hx.1.2 ⟨hx.1.1, h⟩, hx.2⟩
  rcases ((st.activeSet \ (applySimultaneousCommit st σ η V F).activeSet) ∩ S).eq_empty_or_nonempty
    with h0 | ⟨v, hv⟩
  · rw [h0, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg zero_le_two (Real.rpow_nonneg ht.le _)
  obtain ⟨B, hB, hvB⟩ := (Q.install v).mp (hV v hv).1
  refine le_trans ?_ (Q.group_card ht (by linarith) hB)
  refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
  obtain ⟨B', hB', hxB⟩ := (Q.install x).mp (hV x hx).1
  by_cases hEq : B' = B
  · rw [← hEq]; exact Finset.mem_union.mpr hxB
  · exfalso
    have h1 := Q.group_sep ht ht4 hB' hB hEq (Finset.mem_union.mpr hxB) (Finset.mem_union.mpr hvB)
    have h2 : (ResetGeom.torusL1Dist L x v : ℝ) ≤ 18 * (R : ℝ) := by
      exact_mod_cast hS x (hV x hx).2 v (hV v hv).2
    linarith

/-- Constant in the row and cube inputs. -/
def rowC (C_out : ℝ) : ℝ := 2 * locC C_out + 54

variable {P : ScaleParams}

/-- **The committed state has the forms of the state before it, up to `1 + O(t^{s/2})`.** -/
theorem commit_forms_rows (P : ScaleParams) {C_out : ℝ} (hCo : 0 ≤ C_out) :
    ∃ C : ℝ, 0 < C ∧ ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ (H : HorizonConfig P) (η : Torus3D H.L → Bool)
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
  obtain ⟨C, hC, t₁, ht₁, hmain⟩ := commitEps_le P hrC
  have hs2 : 0 < Freedman.sPar / 2 := by unfold Freedman.sPar; norm_num
  refine ⟨C, hC, min t₁ (min (min (1 / 100) (12 / P.c_r)) ((1 / (4 * C)) ^ (Freedman.sPar / 2)⁻¹)),
    by have := P.hcr_pos; positivity,
    fun H η st V F leaf R hne htle => ?_⟩
  have ht := R.t_pos
  have hta : st.t ≤ t₁ := htle.trans (min_le_left _ _)
  have htb : st.t ≤ 1 / 100 := htle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have htd : st.t ≤ 12 / P.c_r :=
    htle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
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
  have he := hmain st.t st.t0 ht hta ht0 ht01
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

/-- Change of the squared diagonal weight at a survivor. -/
lemma wdiag_change {H : HorizonConfig P} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    {V F : Finset (Torus3D H.L)} (hleg : LegalStageBoundary P H η st) {e : ℝ}
    {i : Torus3D H.L} (hi : i ∈ (applySimultaneousCommit st P.σ η V F).activeSet)
    (he : ‖(applySimultaneousCommit st P.σ η V F).fullRes i i - st.fullRes i i‖ ≤ e) :
    ‖((applySimultaneousCommit st P.σ η V F).siteWdiag i) ^ 2 - (st.siteWdiag i) ^ 2‖ ≤
      (P.C_A * e) ^ 2 + P.C_ell ^ 2 * (e * (2 * diagC P + e)) := by
  have hsurv := applySimultaneousCommit_site_surv st P.σ η V F hi
  have hi0 := hsurv.1
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hd := diagC_pos P
  have hU0 := hleg.exact_reset i hi0
  have hUeq := applySimultaneousCommit_siteU_surv st P.σ η V F hi hU0
  have hG := pre_diag_le hleg hi0
  have hkind : ((applySimultaneousCommit st P.σ η V F).site i).kind = (st.site i).kind := hsurv.2.2.1
  have hell : ((applySimultaneousCommit st P.σ η V F).site i).ℓ = (st.site i).ℓ := hsurv.2.2.2.2.1
  have hCA : 0 ≤ P.C_A := P.hcA_pos.le.trans P.hcA_le
  unfold GlobalStageState.siteWdiag
  rw [hkind, hell]
  split_ifs with hk
  · rw [hUeq, hU0, zero_pow two_ne_zero, sub_zero, norm_pow, norm_mul]
    have h1 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul (hleg.A_bounds i hi0).2.1 he (norm_nonneg _) hCA) 2
    have h2 : 0 ≤ P.C_ell ^ 2 * (e * (2 * diagC P + e)) := by positivity
    linarith
  · set G' := (applySimultaneousCommit st P.σ η V F).fullRes i i
    set G := st.fullRes i i
    have h1 : (((st.site i).ℓ : ℂ) * G') ^ 2 - (((st.site i).ℓ : ℂ) * G) ^ 2 =
        ((st.site i).ℓ : ℂ) ^ 2 * ((G' - G) * (2 * G + (G' - G))) := by ring
    have hl := hleg.ell_bounds i hi0
    have hl0 : 0 ≤ (st.site i).ℓ := P.hcell_pos.le.trans hl.1
    rw [h1, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0]
    have h2 : ‖2 * G + (G' - G)‖ ≤ 2 * diagC P + e := by
      refine (norm_add_le _ _).trans (add_le_add ?_ he)
      rw [norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left hG zero_le_two
    have h3 := mul_le_mul he h2 (norm_nonneg _) he0
    have h4 := mul_le_mul (pow_le_pow_left₀ hl0 hl.2 2) h3 (by positivity) (sq_nonneg _)
    have h5 : 0 ≤ (P.C_A * e) ^ 2 := sq_nonneg _
    linarith

/-- **Shifted cap of the committed state**: the cap `ρ` before the commit grows by `O(t^{s/2})`. -/
theorem commit_shifted_rows (P : ScaleParams) {C_out : ℝ} (hCo : 0 ≤ C_out) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : HorizonConfig P) (η : Torus3D H.L → Bool)
      (st : GlobalStageState H.L) (V F : Finset (Torus3D H.L)) (leaf : Torus3D H.L → Prop),
      CommitRows P H η st V F leaf C_out → ∀ ρ : ℝ,
      Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st.activeK)) ρ →
      Traces.OpNormLe (((1 : ℂ) / 2) • (1 + (cst P.σ η st V F).activeK))
        (ρ + C * st.t ^ (Freedman.sPar / 2)) := by
  have hloc := locC_nonneg hCo
  have hd := diagC_pos P
  have hcr := P.hcr_pos
  have hCA : 0 < P.C_A := P.hcA_pos.trans_le P.hcA_le
  set Bh : ℝ := Real.sqrt (diagC P / P.c_r) with hBh
  set a : ℝ := Real.sqrt (2 * locC C_out + 2) with ha
  set d : ℝ := locC C_out + 2 with hdd
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hd0 : 0 < d := by positivity
  have hBh0 : 0 ≤ Bh := Real.sqrt_nonneg _
  refine ⟨P.C_A ^ 2 * (a * (2 * Bh + a)) + ((P.C_A * d) ^ 2 + P.C_ell ^ 2 * (d * (2 * diagC P + d))),
    by positivity, fun H η st V F leaf R ρ hρ => ?_⟩
  have ht := R.t_pos
  have ht1 := R.t_le1
  set x : ℝ := st.t ^ (Freedman.sPar / 2) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos ht _
  have hx1 : x ≤ 1 := Real.rpow_le_one ht.le ht1 (by unfold Freedman.sPar; norm_num)
  have hx2 : st.t ^ Freedman.sPar = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
  obtain ⟨-, hinv2, -⟩ := R.decay_post
  have hsub := CommitRows.surv_sub (P := P) (H := H) (η := η) (st := st) (V := V) (F := F)
  have hin : ∀ i ∈ (applySimultaneousCommit st P.σ η V F).activeSet,
      Real.sqrt (st.t * ∑ j ∈ (applySimultaneousCommit st P.σ η V F).activeSet,
        ‖st.fullRes i j‖ ^ 2) ≤ Bh := fun i hi => by
    refine Real.sqrt_le_sqrt (le_trans (mul_le_mul_of_nonneg_left ?_ ht.le) (pre_ward R.leg (hsub hi)))
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have hdh : ∀ i ∈ (applySimultaneousCommit st P.σ η V F).activeSet,
      Real.sqrt (st.t * ∑ j ∈ (applySimultaneousCommit st P.σ η V F).activeSet,
        ‖(applySimultaneousCommit st P.σ η V F).fullRes i j - st.fullRes i j‖ ^ 2) ≤ a * x :=
    fun i hi => by
      refine (Real.sqrt_le_sqrt (R.h1_row_sq hi)).trans ?_
      rw [hx2, Real.sqrt_mul (by positivity), Real.sqrt_sq hx0.le]
  have h := commit_survivor_shifted_cap P H η st R.leg V F hinv2 hBh0 (by positivity : 0 ≤ a * x)
    (by positivity : 0 ≤ (P.C_A * (d * x)) ^ 2 + P.C_ell ^ 2 * (d * x * (2 * diagC P + d * x))) hρ
    hin hdh (fun i => wdiag_change R.leg i.2 (R.diag_change i.2))
  have h1 : a * x * (2 * Bh + a * x) ≤ a * (2 * Bh + a) * x := by
    have : a * x ≤ a := mul_le_of_le_one_right ha0.le hx1
    calc _ ≤ a * x * (2 * Bh + a) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have h2 : (P.C_A * (d * x)) ^ 2 + P.C_ell ^ 2 * (d * x * (2 * diagC P + d * x)) ≤
      ((P.C_A * d) ^ 2 + P.C_ell ^ 2 * (d * (2 * diagC P + d))) * x := by
    have h3 : d * x ≤ d := mul_le_of_le_one_right hd0.le hx1
    have h4 : x ^ 2 ≤ x := by nlinarith
    have h5 : (P.C_A * (d * x)) ^ 2 ≤ (P.C_A * d) ^ 2 * x := by
      calc _ = (P.C_A * d) ^ 2 * x ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    have h6 : P.C_ell ^ 2 * (d * x * (2 * diagC P + d * x)) ≤
        P.C_ell ^ 2 * (d * (2 * diagC P + d)) * x := by
      calc _ ≤ P.C_ell ^ 2 * (d * x * (2 * diagC P + d)) := by gcongr
        _ = _ := by ring
    linarith
  have h7 := mul_le_mul_of_nonneg_left h1 (sq_nonneg P.C_A)
  have h8 : st.t * ((P.C_A * (d * x)) ^ 2 + P.C_ell ^ 2 * (d * x * (2 * diagC P + d * x))) ≤
      ((P.C_A * d) ^ 2 + P.C_ell ^ 2 * (d * (2 * diagC P + d))) * x :=
    (mul_le_of_le_one_left (by positivity) ht1).trans h2
  have h9 : 0 ≤ ((P.C_A * d) ^ 2 + P.C_ell ^ 2 * (d * (2 * diagC P + d))) * x := by positivity
  refine Traces.opNormLe_mono h ?_
  linarith

end

end Anderson3D.GapCForm
