import Anderson3D.GapCFormGroup
import Anderson3D.MasterRepair3Room
import Anderson3D.GapCLegalNextCore

/-!
# Part C: the form fields of `PreCommitCore`

`commit_core_forms`: from the standing row data `CommitRows` and the mid-stage clauses (`BufferedLegal`
for `Buf0.BfMid`, `midRoom`), the committed state has

* `hbroad_comm`, `hsharp_comm`, `hD_nn`, `hD_pre_slack` with explicit constants, `hB_comm` with
  `ρ_comm = rhoMid P + C t_s^{s/2}`;
* `FormMargins`: for every reset error `ε_form` within the room `ε₀` of `Buf0.AllRooms`, the three
  constant inequalities of `hform_margin` over `Buf0.Bf`, and the level `csLevel (s+1)`.

`C`, `C₁'` and the clock threshold depend only on `P`, `C_out` and the sweep constant `C₁`.
-/

namespace Anderson3D.GapCForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapCLegal
open Anderson3D.StageTrans Anderson3D.GapALegal Anderson3D.GapCRow
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Stage0Discharge Anderson3D.Multiscale
open AndersonTools

noncomputable section

/-- Lower constant: two relative errors within an additive room. -/
lemma room_down {a b c c' ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc' : 0 ≤ c') (hc : c ≤ c' - ρ)
    (h : (a + b) * c' ≤ ρ) : c ≤ (1 + a)⁻¹ * ((1 + b)⁻¹ * c') := by
  have h1 : 1 - (a + b) ≤ (1 + a)⁻¹ * (1 + b)⁻¹ := by
    rw [← mul_inv, ← one_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (add_nonneg ha hb), sq_nonneg a,
      sq_nonneg b]
  have h2 := mul_le_mul_of_nonneg_right h1 hc'
  rw [← mul_assoc]; linarith

/-- Upper constant: two relative errors within an additive room. -/
lemma room_up {a b C C' ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha4 : a ≤ 1 / 4) (hb4 : b ≤ 1 / 4)
    (hC' : 0 ≤ C') (hC : C' + ρ ≤ C) (h : 2 * (a + b) * C' ≤ ρ) :
    (1 - a)⁻¹ * ((1 - b)⁻¹ * C') ≤ C := by
  have ha1 : 0 < 1 - a := by linarith
  have hb1 : 0 < 1 - b := by linarith
  have h1 : (1 - a)⁻¹ * (1 - b)⁻¹ ≤ 1 + 2 * (a + b) := by
    rw [← mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [mul_nonneg ha hb, mul_nonneg ha (sub_nonneg.2 ha4), mul_nonneg hb (sub_nonneg.2 hb4)]
  have h2 := mul_le_mul_of_nonneg_right h1 hC'
  rw [← mul_assoc]; linarith

/-- **The constants of `hform_margin`**: every reset error `e ≤ 1/4` which fits, together with the
commit error `ε`, in the room `ε₀` of the stage. -/
structure FormMargins (P : ScaleParams) (H : HorizonConfig P) (I : Buf0.Incl P) (π : Buf0.Par) (s : ℕ)
    (ε c_b C_b C_sh : ℝ) : Prop where
  broad : ∀ e ε₀ : ℝ, 0 ≤ e → e ≤ 1 / 4 → Buf0.AllRooms P H I π s ε₀ →
    2 * (e + ε) * P.C_broad ≤ ε₀ →
    (Buf0.Bf P H I π).c_broad (s + 1) ≤ (1 + e)⁻¹ * c_b ∧
      (1 - e)⁻¹ * C_b ≤ (Buf0.Bf P H I π).C_broad (s + 1)
  sharp : ∀ e ε₀ : ℝ, 0 ≤ e → e ≤ 1 / 4 → 0 ≤ ε₀ → Buf0.AllRooms P H I π s ε₀ →
    2 * (e + ε) * P.C_sharp ≤ 3 * ε₀ * (P.C_sharp - stage0Csharp (bandDelta P.u P.v)) →
    (1 - e)⁻¹ * C_sh ≤ csLevel P π (s + 1)

/-- **The form fields of `PreCommitCore`** for the committed state. -/
theorem commit_core_forms (P : ScaleParams) {C_out C₁ : ℝ} (hCo : 0 ≤ C_out) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ C₁' : ℝ, 0 < C₁' ∧ ∃ t₁ : ℝ, 0 < t₁ ∧
    ∀ (H : HorizonConfig P) (I : Buf0.Incl P) (π : Buf0.Par) (s : ℕ) (η : Torus3D H.L → Bool)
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
        FormMargins P H I π s ε c_b C_b C_sh ∧
        Traces.OpNormLe (((1 : ℂ) / 2) • (1 + (cst P.σ η st V F).activeK))
          (rhoMid P + C * H.clock s ^ (Freedman.sPar / 2)) := by
  obtain ⟨Ca, hCa, t₁, ht₁, hforms⟩ := commit_forms_rows P hCo
  obtain ⟨Cb, hCb, hcap⟩ := commit_shifted_rows P hCo
  refine ⟨Ca + Cb, by positivity, C₁ + 2 * Ca * (2 + C₁), by positivity, t₁, ht₁,
    fun H I π s η st V F leaf hcl R hfrac hb hroom => ?_⟩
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
  obtain ⟨ε, he0, he, he4, h⟩ := hforms H η st V F leaf R hne (hst1.trans hcl)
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
  refine ⟨ε, _, _, _, _, he0, ?_, ?_, hbr, hsh, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · nlinarith [mul_nonneg hCb.le hx0]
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
  · refine Traces.opNormLe_mono (hcap H η st V F leaf R _ hroom.shifted) ?_
    have h2 := mul_le_mul_of_nonneg_left hx hCb.le
    have h3 := mul_nonneg hCa.le hx0
    linarith

end

end Anderson3D.GapCForm
