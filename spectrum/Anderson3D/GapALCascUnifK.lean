import Anderson3D.GapALCascRunK
import Anderson3D.GapALCascDefK
import Anderson3D.GapALCascFld
import Anderson3D.GapALCascDriftFld

/-!
# Part A, channel `L`: uniform cascade bounds

`casc_drift_run` is the field `drift` of `CascBd`, `cascUnif` the proof of `CascUnif`: the cascade
bounds at every unstopped state with the prestate conditions and the broad comparison, with
constants and thresholds that are functions of `fld P`.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.GapAL Anderson3D.GapALCasc Anderson3D.GapAUniform
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} [PassFam]

omit [PassFam] in
open Classical in
/-- A sum over slots that vanishes outside the late coupled ones. -/
lemma sum_late_eq (T : TileConfig P H s l) (st : TileExecState P H T) {n : ℕ} (X : Fin n → Torus3D H.L)
    (F : Fin n → Matrix (PortIdx T) (PortIdx T) ℂ) (hF : ∀ i, ¬ LateC T st (X i) → F i = 0) :
    ∑ i, F i = ∑ i : {i // LateC T st (X i)}, F i.1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => LateC T st (X i)),
    Finset.sum_eq_zero (s := Finset.univ.filter fun i => ¬ LateC T st (X i))
      (fun i h => hF i (Finset.mem_filter.mp h).2), add_zero]
  exact Finset.sum_subtype _ (fun i => by simp) F

omit [PassFam] in
open Classical in
/-- `casc_drift_le` for the slots of a step, with the state, the slots and the samples as variables. -/
lemma drift_slots {B_cap : ℕ} {C_pre C_8 C_cross C_B C_casc : ℝ} (hCB : 1 ≤ C_B)
    (hCB3 : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B) (hCc : 1 ≤ C_casc) {T : TileConfig P H s l}
    {st : TileExecState P H T} (hpp : PortPre T st C_pre) (hbr : BroadN T C_pre st) (ht1 : T.t ≤ 1)
    (hlam1 : H.lam ≤ 1) (hB_le : T.B_cap ≤ B_cap) {n : ℕ} {U : Type} [Fintype U]
    (X : Fin n → Torus3D H.L) (hinj : Function.Injective X) (hX : ∀ i, X i ∈ T.Q_0) (wt : U → ℝ)
    (hwt : ∀ u, 0 ≤ wt u) (W : Fin n → U → TileOmega P H T) (E2 : Fin n → U → Prop)
    (Dm : Fin n → U → Matrix (PortIdx T) (PortIdx T) ℂ)
    (hf : ∀ i, LateC T st (X i) →
      (∑ u, (if RevAt T st (X i) (W i u) then wt u else 0) ≤ 2 * T.t / H.lam ^ 2) ∧
      (∑ u, (if E2 i u then wt u else 0) ≤
        8 * C_B * T.t ^ (-3 * Freedman.uPar) * (T.t / H.lam ^ 2) ^ 2) ∧
      ∀ u, RevAt T st (X i) (W i u) →
        CascOut T st (X i) (hX i) C_pre C_8 C_cross C_B C_casc (cId T st (X i) true) (E2 i u) (Dm i u))
    (hs : ∀ i, LateC T st (X i) → ‖cId T st (X i) true‖ ≤ C_casc * (H.lam / Real.sqrt T.t) ∧
      |tilePortP T st (bitPortOf T (X i) (hX i)) ^ 2 / slotD T st (bitPortOf T (X i) (hX i))| ≤ 2) :
    ‖∑ i, ∑ u, wt u • (if RevAt T st (X i) (W i u) then Dm i u -
        rieszN T (singleSlotLWeight T st (bitPortOf T (X i) (hX i)) (cId T st (X i) true)
          (slotD T st (bitPortOf T (X i) (hX i)))) else 0)‖ ≤
      cDriftC P C_pre C_B C_casc * T.t ^ Freedman.aStarPar := by
  rw [sum_late_eq T st X _ fun i hL => Finset.sum_eq_zero fun u _ => by
    rw [ite_eq_right fun h : RevAt T st (X i) (W i u) => hL h.1, smul_zero]]
  by_cases hlate : T.isLate = true
  · exact casc_drift_le (C_8 := C_8) (C_cross := C_cross) hCB hCB3 hCc hpp hbr ht1 hlam1 hlate hB_le
      (fun i : {i // LateC T st (X i)} => X i.1) (fun i j h => Subtype.ext (hinj h))
      (fun i => hX i.1) (fun _ u => wt u) (fun _ u => hwt u) (fun i u => RevAt T st (X i.1) (W i.1 u))
      (fun i u => E2 i.1 u) (fun i => (hf i.1 i.2).1) (fun i => (hf i.1 i.2).2.1)
      (fun i => cId T st (X i.1) true) (fun i => (hs i.1 i.2).1)
      (fun i => slotD T st (bitPortOf T (X i.1) (hX i.1))) (fun i => (hs i.1 i.2).2)
      (fun i u => Dm i.1 u) fun i => (hf i.1 i.2).2.2
  · have he : IsEmpty {i // LateC T st (X i)} := ⟨fun i => hlate i.2.2.2.1⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
    exact mul_nonneg (cDriftC_nonneg hpp.hC_pos (by linarith) (by linarith))
      (Real.rpow_nonneg T.t_pos.le _)

open Classical in
/-- **The field `drift` of `CascBd`.** -/
theorem casc_drift_run (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T)
    (hns : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    {B_cap : ℕ} {C_pre C_8 C_cross C_B0 C_casc0 C_B C_casc : ℝ} (hCc : 1 ≤ C_casc)
    (hCB1 : 1 ≤ C_B) (hCB_ge0 : C_B0 ≤ C_B) (hCB_geB : (B_cap : ℝ) ≤ C_B)
    (hCB_ge3 : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B) (hCc_ge0 : C_casc0 ≤ C_casc)
    (hB_le : T.B_cap ≤ B_cap) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1)
    (ht_q0 : T.t ≤ (1 / (12 * ((B_cap : ℝ) + 1))) ^ (1 / (5 - Freedman.uPar)))
    (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hbr : BroadN T C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hward : CascWardAt T (runTilePrefix T st0 initSign A_pass k ω) C_cross)
    (hgram : CascGramAt T (runTilePrefix T st0 initSign A_pass k ω) C_8)
    (hport : CascPortAt T (runTilePrefix T st0 initSign A_pass k ω) B_cap C_pre C_B0 C_casc0)
    (hslot : CascSlotAt T (runTilePrefix T st0 initSign A_pass k ω) C_casc) (ξ : Bool) :
    ‖∑ idx : Fin (T.numSlots - k), ∑ u : RestU T st0 initSign A_pass k hk ω,
      (∏ c, (tileP T).margin c.1 (u c)) • eN T st0 initSign A_pass k hk ω hns ξ idx u‖ ≤
        cDriftC P C_pre C_B C_casc * T.t ^ Freedman.aStarPar := by
  have hmem := slotX_mem T st0 initSign A_pass k hk ω hns
  have hfacts := fun (idx : Fin (T.numSlots - k)) (hL : LateC T (runTilePrefix T st0 initSign A_pass k ω)
      (slotX T st0 initSign A_pass k hk ω hns idx)) =>
    casc_facts T st0 initSign A_pass k hk ω hns hCB1 hCB_ge0 hCB_geB hCB_ge3
      hCc_ge0 hB_le ht1 ht_q0 hpre hward hgram hport idx hL ξ
  dsimp only at hfacts
  have hsl := fun (idx : Fin (T.numSlots - k)) (hL : LateC T (runTilePrefix T st0 initSign A_pass k ω)
      (slotX T st0 initSign A_pass k hk ω hns idx)) =>
    hslot (hmem idx).1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hL.1]; decide⟩)
      (hmem idx).2.1 (hmem idx).2.2 hL.1 hL.2.1
  have key := drift_slots (C_8 := C_8) (C_cross := C_cross) hCB1 hCB_ge3 hCc (portPre_of_cond hpre ht1)
    hbr ht1 hlam1 hB_le (slotX T st0 initSign A_pass k hk ω hns)
    (slotX_inj T st0 initSign A_pass k hk ω hns) (fun idx => (hmem idx).2.2)
    (fun u : RestU T st0 initSign A_pass k hk ω => ∏ c, (tileP T).margin c.1 (u c))
    (fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c))
    (fun idx u => stepOverride T st0 initSign A_pass k hk ω idx ξ u)
    (fun idx u => CascE2 T (runTilePrefix T st0 initSign A_pass k ω)
      (slotX T st0 initSign A_pass k hk ω hns idx) (stepOverride T st0 initSign A_pass k hk ω idx ξ u))
    (fun idx u => dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u))
    (fun idx hL => ⟨by convert (hfacts idx hL).1, by convert (hfacts idx hL).2.1,
      fun u hr => (hfacts idx hL).2.2 u hr⟩) hsl
  unfold eN slotP
  dsimp only
  exact key

omit [PassFam] in
/-- **Uniform cascade bounds.** -/
theorem cascUnif (B_cap : ℕ) (hB : 100 ≤ B_cap) (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre)
    (hA_pass : 1 ≤ A_pass) : CascUnif B_cap C_pre A_pass C_tile := by
  obtain ⟨gB0, gC0, gB, gC, g8, gX, gt, gl, h⟩ := casc_inputs_unif B_cap hB C_pre A_pass hC_pre hA_pass
  obtain ⟨gV, hV⟩ := exists_fld_fun (fun P => max (cVarC P C_pre (g8 (fld P)) (gX (fld P)) (gB (fld P)) (gC (fld P))) 1)
    fun P P₀ h => by rw [h, cVarC_fld h]
  obtain ⟨gD, hD⟩ := exists_fld_fun (fun P => max (cDriftC P C_pre (gB (fld P)) (gC (fld P))) 1)
    fun P P₀ h => by rw [h, cDriftC_fld h]
  obtain ⟨gS, hS⟩ := exists_fld_fun (fun P => max (cStepC P C_pre (gB (fld P)) (gC (fld P))) 1)
    fun P P₀ h => by rw [h, cStepC_fld h]
  refine ⟨gV, gD, gS, gt, gl, fun P => ?_⟩
  obtain ⟨⟨hB0, hC0, hB1, hBB, hB3, hC1, h80, hX0, ht0, ht2, hl0, hl1⟩, hin⟩ := h P
  rw [hV, hD, hS]
  refine ⟨⟨lt_of_lt_of_le one_pos (le_max_right _ _), lt_of_lt_of_le one_pos (le_max_right _ _),
    lt_of_lt_of_le one_pos (le_max_right _ _), ht0, hl0⟩, ?_⟩
  intro _ H s l T st0 initSign hB_le _ _ ht hlam k hk ω hns hpre hbr
  have ht1 : T.t ≤ 1 := (ht.trans ht2).trans (by norm_num)
  have hlam1 := hlam.trans hl1
  obtain ⟨htq, hward, hgram, hport, hslot⟩ := hin T _ hB_le ht hlam hpre
  exact {
    var := fun ξ b => (casc_var T st0 initSign A_pass k hk ω hns hC_pre h80 hX0 hC1 hB1 hB0 hBB hB3
      hC0 hB_le ht1 hlam1 htq hpre hbr hward hgram hport ξ b).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg T.t_pos.le _)) (Traces.vecNormSq_nonneg b))
    drift := fun ξ => (casc_drift_run T st0 initSign A_pass k hk ω hns hC1 hB1 hB0 hBB hB3
      hC0 hB_le ht1 hlam1 htq hpre hbr hward hgram hport hslot ξ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg T.t_pos.le _))
    step := fun idx ξ u hr => by
      have h1 := casc_step T st0 initSign A_pass k hk ω hns hC_pre hC1 hB1 hB0 hBB hB3
        hC0 hB_le ht1 hlam1 htq hpre hbr hward hgram hport idx ξ u hr
      exact ⟨h1.1, h1.2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg T.t_pos.le _))⟩ }

omit [PassFam] in
/-- **Uniform cascade bounds** for the passive set `passSet T st0`, from `TilePrestateCondKS`. -/
theorem cascUnifS (B_cap : ℕ) (hB : 100 ≤ B_cap) (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre)
    (hA_pass : 1 ≤ A_pass) : CascUnifS B_cap C_pre A_pass C_tile :=
  (cascUnif B_cap hB C_pre A_pass C_tile hC_pre hA_pass).toS

end

end Anderson3D.OrdinaryTile.GapAPass
