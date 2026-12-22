import Anderson3D.GapCLegalNext
import Anderson3D.GapCGeoCommit

/-!
# Part C: the commit + second reset, two-level form (G1, G3, G4)

* `ClrInstall`: the installed set is covered by separated clearing groups; `clrInstall_of_rule`
  derives it from the installation rule `GapC.ClearingRule`;
* `commit_cover`: the metric clause through the commit;
* `commit_legal_two_level`: `BufLegalMMid (s+1)` in, `LegalStageBoundary` and `BufLegalM (s+1)` out.
  The coordinate margins are consumed from `Bf (s+1)` against `BfMid (s+1)`.
-/

namespace Anderson3D.GapCLegal

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open AndersonTools

noncomputable section

/-! ## 1. Installed groups -/

/-- The installed set lies in clearing groups of at most `Sc.Mc k` sites, pairwise at distance
`≥ Sc.Dc k`. -/
def ClrInstall (L : ℕ) [NeZero L] (Sc : InstallScales) (k : ℕ) (V : Finset (Torus3D L)) : Prop :=
  ∃ G : Finset (Finset (Torus3D L)), SepGroups L (Sc.Mc k) (Sc.Dc k) G ∧ ∀ v ∈ V, ∃ B ∈ G, v ∈ B

/-- **G3. Clearing groups from the installation rule** (`B ∪ T_ext B`, `B ∈ Succ`). -/
theorem clrInstall_of_rule {L : ℕ} [NeZero L] {Sc : InstallScales} {k : ℕ} {st : GlobalStageState L}
    {V F : Finset (Torus3D L)} {leaf : Torus3D L → Prop} (Q : GapC.ClearingRule st V F leaf)
    (ht : 0 < st.t) (ht4 : st.t ≤ 1 / 4)
    (hM : 2 * st.t ^ (-(1 + Freedman.ehPar)) ≤ (Sc.Mc k : ℝ))
    (hD : Sc.Dc k ≤ 1 / 2 * st.t ^ (-(8 : ℝ))) : ClrInstall L Sc k V := by
  classical
  refine ⟨Q.Succ.image fun B => B ∪ Q.T_ext B, ⟨?_, ?_⟩, ?_⟩
  · intro B' hB'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
    exact_mod_cast (Q.group_card ht (by linarith) hB).trans hM
  · intro B₁' h₁' B₂' h₂' hne u hu w hw
    obtain ⟨B₁, h₁, rfl⟩ := Finset.mem_image.mp h₁'
    obtain ⟨B₂, h₂, rfl⟩ := Finset.mem_image.mp h₂'
    exact hD.trans (Q.group_sep ht ht4 h₁ h₂ (fun h => hne (by rw [h])) hu hw)
  · intro v hv
    obtain ⟨B, hB, hvB⟩ := (Q.install v).mp hv
    exact ⟨_, Finset.mem_image_of_mem _ hB, Finset.mem_union.mpr hvB⟩

/-- **The metric clause through the commit.** -/
theorem commit_cover {P : ScaleParams} {H : HorizonConfig P} {Sc : InstallScales} {s : ℕ}
    (hs : s + 1 ≤ H.J_clear) {T V : Finset (Torus3D H.L)}
    (hin : InstallCover H.L Sc (midIndex H (s + 1)) T) (hV : ClrInstall H.L Sc (s + 1) V) :
    InstallCover H.L Sc (outIndex H (s + 1)) (T ∪ V) := by
  obtain ⟨G₀, hG₀, hcov⟩ := hV
  refine hin.add (midIndex_sub_outIndex H (s + 1)) (f₀ := (true, s + 1)) (G₀ := G₀) ?_ ?_ ?_ ?_
  · rw [midIndex, mem_famIndex]; simp
  · rw [outIndex, mem_famIndex]; exact Or.inr ⟨rfl, by simp, by simp, hs⟩
  · simpa [InstallScales.M, InstallScales.D, GapC.famM, GapC.famD] using hG₀
  · intro v hv hvT
    exact hcov v ((Finset.mem_union.mp hv).resolve_left hvT)

/-- The committed state has at least `11/12` active sites (strictly more than half). -/
theorem commit_active_strong {P : ScaleParams} {H : HorizonConfig P} {Sc : InstallScales}
    (hNum : InstallNumerics P H Sc) {s : ℕ} (hs : s + 1 ≤ H.J_clear) {η : Torus3D H.L → Bool}
    (st : GlobalStageState H.L) (V F : Finset (Torus3D H.L))
    (hin : InstallCover H.L Sc (midIndex H (s + 1)) st.terminalSet)
    (hV : ClrInstall H.L Sc (s + 1) V) :
    11 * H.L ^ 3 ≤ 12 * (cst P.σ η st V F).activeSet.card := by
  refine cover_active_strong hNum (hs.trans H.hJ_le) _ ?_
  rw [StageTrans.applySimultaneousCommit_terminalSet]
  exact commit_cover hs hin hV

/-! ## 2. The two-level theorem -/

/-- **G4. Commit + second reset at one energy.** Input: `BufLegalMMid` at `s + 1` (the first-reset
state). Output: stage `s + 1`, legality, and `BufLegalM` at `s + 1`. `An` holds the analytic
hypotheses of the second reset, with margins against `Bf (s+1)` and pre-reset bounds from
`BfMid (s+1)`; `hA1_room` is the increment needed for the clause `‖A - 1‖ ≤ A1`. -/
theorem commit_legal_two_level {P : ScaleParams} {H : HorizonConfig P} {Bf BfMid : StageBuffers P H}
    (hO : StageBuffersOrd Bf) (hOm : StageBuffersOrd BfMid) {Sc : InstallScales}
    (hNum : InstallNumerics P H Sc) {η : Torus3D H.L → Bool} {s : ℕ} (hs_clear : s + 1 ≤ H.J_clear)
    (hN : BufNested BfMid Bf (s + 1)) (st : GlobalStageState H.L)
    (hb : BufLegalMMid P H BfMid Sc (s + 1) η st) (V F : Finset (Torus3D H.L))
    (hV : ClrInstall H.L Sc (s + 1) V)
    (z₂ rStored₂ : {i // i ∈ (cst P.σ η st V F).activeSet} → ℂ)
    (An : PreCommitAnalytic (bufP Bf hO (s + 1)) (bufH H hO (s + 1)) η s st V F z₂ rStored₂
      (BfMid.c_r (s + 1)) (BfMid.C_r (s + 1)) (BfMid.c_A (s + 1)) (BfMid.C_A (s + 1)))
    (hA1_room : BfMid.A1 (s + 1) + (2 * Bf.M_aux (s + 1) + 2 * st.t * BfMid.C_r (s + 1) +
      st.t * An.θ₂) * An.θ₂ ≤ Bf.A1 (s + 1)) :
    (nst P.σ η st V F z₂ rStored₂).stage = s + 1 ∧
      LegalStageBoundary P H η (nst P.σ η st V F z₂ rStored₂) ∧
      BufLegalM P H Bf Sc (s + 1) η (nst P.σ η st V F z₂ rStored₂) := by
  have hsm : s + 1 ≤ H.m := hs_clear.trans H.hJ_le
  have hleg := hb.buf.legal
  have hst : st.t = H.clock (s + 1) := by rw [hleg.t_eq, hb.buf.stage_eq]
  have ht0 : 0 < st.t := hst ▸ H.clock_pos (s + 1)
  have hcr0 : 0 < BfMid.c_r (s + 1) := P.hcr_pos.trans_le (BfMid.hc_r _)
  have hcA0 : 0 < BfMid.c_A (s + 1) := P.hcA_pos.trans_le (BfMid.hc_A _)
  have hCr0 : 0 ≤ BfMid.C_r (s + 1) := hcr0.le.trans (hOm.r_le _)
  have hCA0 : 0 ≤ BfMid.C_A (s + 1) := hcA0.le.trans (hOm.A_le _)
  have hsurv : ∀ i ∈ (cst P.σ η st V F).activeSet, i ∈ st.activeSet := fun i hi =>
    (StageTrans.applySimultaneousCommit_site_surv st P.σ η V F hi).1
  -- geometry
  have hcov : InstallCover H.L Sc (outIndex H (s + 1)) (cst P.σ η st V F).terminalSet := by
    rw [StageTrans.applySimultaneousCommit_terminalSet]
    exact commit_cover hs_clear hb.met hV
  have hmetric : ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 -
      P.C_met * st.t ^ (-(103 / 100 : ℝ)) ≤
        ResetGeom.collapsedDist H.L (cst P.σ η st V F).terminalSet x y := fun x y => by
    rw [hst]; exact cover_metric hNum hsm hcov x y
  have hfrac : H.L ^ 3 ≤ 2 * (cst P.σ η st V F).activeSet.card := cover_active_frac hNum hsm _ hcov
  -- coordinates of the survivors
  have hA1 : ∀ i ∈ (cst P.σ η st V F).activeSet, ‖st.siteA i - 1‖ +
      (2 * Bf.M_aux (s + 1) + 2 * st.t * BfMid.C_r (s + 1) + st.t * An.θ₂) * An.θ₂ ≤
        Bf.A1 (s + 1) := fun i hi => by
    have := (hb.buf.A_buf i (hsurv i hi)).2.2
    linarith
  have hmain := commit_legal_of_analytic (bufP Bf hO (s + 1)) (bufH H hO (s + 1)) η hs_clear st
    (legal_bufP_of_nested hO hN hb.buf) hb.buf.stage_eq V F z₂ rStored₂ An hcr0 (hOm.r_le _) hcA0
    hCA0 hmetric hfrac (fun i hi => hb.buf.r_buf i (hsurv i hi))
    (fun i hi => ⟨(hb.buf.A_buf i (hsurv i hi)).1, (hb.buf.A_buf i (hsurv i hi)).2.1, by
      have h1 := hA1 i hi
      have h2 := Bf.hA1 (s + 1)
      change ‖st.siteA i - 1‖ ≤ 1 / 3 -
        (2 * Bf.M_aux (s + 1) + 2 * st.t * BfMid.C_r (s + 1) + st.t * An.θ₂) * An.θ₂
      linarith⟩)
  -- the `A1` clause of the output
  have hA1_out : ∀ i ∈ (nst P.σ η st V F z₂ rStored₂).activeSet,
      ‖(nst P.σ η st V F z₂ rStored₂).siteA i - 1‖ ≤ Bf.A1 (s + 1) := by
    intro i hi'
    have hi : i ∈ (cst P.σ η st V F).activeSet := hi'
    have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
    have hℓ : ∀ j ∈ (cst P.σ η st V F).activeSet, 0 < ((cst P.σ η st V F).site j).ℓ :=
      fun j hj => by
        have hsj := StageTrans.applySimultaneousCommit_site_surv st P.σ η V F hj
        rw [hsj.2.2.2.2.1]
        exact P.hcell_pos.trans_le (hleg.ell_bounds j hsj.1).1
    have hr : ∀ j ∈ (cst P.σ η st V F).activeSet,
        BfMid.c_r (s + 1) ≤ ((cst P.σ η st V F).site j).rExact.im ∧
          ‖((cst P.σ η st V F).site j).rExact‖ ≤ BfMid.C_r (s + 1) := fun j hj => by
      have hsj := StageTrans.applySimultaneousCommit_site_surv st P.σ η V F hj
      rw [hsj.2.2.2.2.2.1]
      exact ⟨(hb.buf.r_buf j hsj.1).1, (hb.buf.r_buf j hsj.1).2.2⟩
    have ha : ∀ j ∈ (cst P.σ η st V F).activeSet,
        |((cst P.σ η st V F).site j).a| ≤ Bf.M_aux (s + 1) := fun j hj => by
      have hsj := StageTrans.applySimultaneousCommit_site_surv st P.σ η V F hj
      rw [hsj.2.2.2.1]
      exact (hb.buf.a_buf j hsj.1).trans hN.M_aux
    let P_r := stageResetParams (cst P.σ η st V F) ht0 hℓ An.hTT_comm
    let r_pre : {x // x ∈ (cst P.σ η st V F).activeSet} → ℂ :=
      fun j => ((cst P.σ η st V F).site j.1).rExact
    have hr_post : ∀ j, 0 < ((r_pre + z₂) j).im := fun j => by
      simp only [Pi.add_apply, Complex.add_im]
      have h1 := (hr j.1 j.2).1
      have h2 := (abs_le.1 (Complex.abs_im_le_norm (z₂ j))).1
      have h3 := (norm_le_pi_norm z₂ j).trans An.hz₂
      have h5 := (div_le_iff₀ hcr0).1 An.hθ4
      show 0 < ((cst P.σ η st V F).site j.1).rExact.im + (z₂ j).im
      linarith
    have hbr_pre := stage_schur_bridge hL3 (cst P.σ η st V F) ht0 hℓ An.hTT_comm
      (fun j hj => hcr0.trans_le (hr j hj).1)
    have hbr_post := updateActiveR_schur_bridge hL3 (cst P.σ η st V F) ht0 hℓ An.hTT_comm
      (r_pre + z₂) rStored₂ hr_post
    have hAp := resetParams_siteA_pVec_perturb P_r r_pre z₂ hcr0 hcA0
      (hO.M_aux_pos (s + 1)).le hCr0 An.hθ0 An.hz₂ (fun j => (hr j.1 j.2).1)
      (fun j => (hr j.1 j.2).2) (fun j => ha j.1 j.2)
      (fun j => by
        rw [← hbr_pre.2.2.2.1 j, StageTrans.applySimultaneousCommit_siteA_surv st P.σ η V F j.2]
        exact (hb.buf.A_buf j.1 (hsurv j.1 j.2)).1) An.hA_margin.1
    have hpost : (nst P.σ η st V F z₂ rStored₂).siteA i = P_r.siteA (r_pre + z₂) ⟨i, hi⟩ :=
      hbr_post.2.2.2.1 ⟨i, hi⟩
    have hpre : st.siteA i = P_r.siteA r_pre ⟨i, hi⟩ := by
      rw [← StageTrans.applySimultaneousCommit_siteA_surv st P.σ η V F hi]
      exact hbr_pre.2.2.2.1 ⟨i, hi⟩
    have hdiff := hAp.1 ⟨i, hi⟩
    have hPt : P_r.t = st.t := rfl
    rw [hPt] at hdiff
    have h1 := hA1 i hi
    rw [hpre] at h1
    rw [hpost]
    have htri := norm_add_le (P_r.siteA r_pre ⟨i, hi⟩ - 1)
      (P_r.siteA (r_pre + z₂) ⟨i, hi⟩ - P_r.siteA r_pre ⟨i, hi⟩)
    rw [show P_r.siteA r_pre ⟨i, hi⟩ - 1 + (P_r.siteA (r_pre + z₂) ⟨i, hi⟩ -
      P_r.siteA r_pre ⟨i, hi⟩) = P_r.siteA (r_pre + z₂) ⟨i, hi⟩ - 1 by ring] at htri
    linarith
  have hbuf : BufferedLegal P H Bf (s + 1) η (nst P.σ η st V F z₂ rStored₂) :=
    buffered_of_legal_bufP hO (s + 1) η _ hmain.2 hmain.1 hA1_out
  exact ⟨hmain.1, hbuf.legal, hbuf, by rw [updateActiveR_terminalSet]; exact hcov⟩

end

end Anderson3D.GapCLegal
