import Anderson3D.GapAJoinTiles
import Anderson3D.GapARetryRecPath
import Anderson3D.GapALegalFormTileRho

/-!
# Part A, form records: the block of the trial at position `j`

* `conv_im`: the preconversion keeps the imaginary part of the effective field.
* **`exists_last_block`**: `BlockRec` of the preconversion and the first `k` slots of a trial (first trial
  or retry) at a good prefix `k`, with factor `327 formClk t` and the far term `tileFar`. Inputs: the entry
  facts `TileEntry` and the prestate condition at the good prefixes before `k`. The clock is chosen
  before `σ`; it depends on `fld P₀`, `C_met`, `C_sp`, `CD`, `A_pass`, `C_pre` and the cascade cap.
-/

namespace Anderson3D.OrdinaryTile.GapARetry

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapA.Exec
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapALegalForm Anderson3D.GapAL Anderson3D.GapAJoin Anderson3D.GapA.Sched
open Anderson3D.OrdinaryTile.GapAPre hiding PreFacts
open Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapBIn
open Anderson3D.GapAUniform (fld Fld)
open AndersonTools

noncomputable section

section Conv

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {A_pass : ℝ} {σ₀ : Torus3D H.L → Bool} {st1 : GlobalStageState H.L} {m : Torus3D H.L → ℝ}
  {ω : TileOmega P H T} {Bs : MassState H.L} {t : ℝ}

/-- The preconversion does not change the imaginary part of the effective field. -/
lemma conv_im (hB : (ofAcc t st1 m).Same Bs) {x : Torus3D H.L} (hm : m x * T.t ≠ 0) :
    ((ofExec T (runTileFreeM T st1 m σ₀ A_pass 0 ω)).site x).rExact.im = (Bs.site x).rExact.im := by
  have h1 : (Bs.site x).rExact = (st1.site x).rExact := by
    obtain ⟨c1, c2, c3, c4⟩ := hB.core x
    first | exact c1 | exact c2 | exact c3 | exact c4
  rw [h1]
  change (if x ∈ T.preconvSet st1 then preconvertSite (m x * T.t) (st1.site x) else
    st1.site x).rExact.im = _
  split_ifs
  · exact preconvertSite_im hm _
  · rfl

end Conv

/-- **The block of the trial at a good prefix**, for the first trial and for the retry, with the clock
before `σ`. -/
theorem exists_last_block (P₀ : ScaleParams) (hsp₀ : 0 ≤ P₀.C_sp) {A_pass : ℝ} (hA0 : 0 ≤ A_pass)
    {CD : ℝ} (hCD : 0 ≤ CD) {ρ₁ : ℝ} (hρ : ρ₁ < 1) (C_pre : ℝ) (B₀ : ℕ) (hC₀ : 0 ≤ schedC B₀) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams), fld P = fld P₀ → P.C_met = P₀.C_met → P.C_sp = P₀.C_sp →
      ∀ (CD' : ℝ) (hCD' : 0 ≤ CD'), CD' = CD →
      ∀ (H : HorizonConfig P) (I : SchedInp P H) (s : Fin H.m)
      (i : Fin (I.grid s).nT) (aux : Bool) (hC : 0 ≤ schedC I.B) (hCsp : 0 ≤ P.C_sp) (Rv η X : ℝ)
      (st1 : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (σ₁ : Torus3D H.L → Bool)
      (Bs : MassState H.L) (A₀ : Finset (Torus3D H.L)),
      I.B = B₀ → H.clock s.val ≤ t₀ →
      TileEntry (I.cfg s i aux) (rowK (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) (clkOf H s.val))
        (rowR (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) CH_nn hCsp (clkOf H s.val))
        A_pass Rv η X σ₁ st1 m →
      (ofAcc (H.clock s.val) st1 m).Same Bs → st1.activeSet ⊆ A₀ →
      ∀ (ωT : TileOmega P H (I.cfg s i aux)) (k : ℕ), k ≤ (I.cfg s i aux).numSlots →
      prefixGood (I.cfg s i aux) (fun j =>
        runTilePrefixK (I.cfg s i aux) (passSet (I.cfg s i aux) st1) st1 m σ₁ A_pass j ωT) k →
      (∀ j < k, prefixGood (I.cfg s i aux) (fun j =>
          runTilePrefixK (I.cfg s i aux) (passSet (I.cfg s i aux) st1) st1 m σ₁ A_pass j ωT) j →
        TilePrestateCondKS P H (I.cfg s i aux) (passSet (I.cfg s i aux) st1) A_pass C_pre
          (runTilePrefixK (I.cfg s i aux) (passSet (I.cfg s i aux) st1) st1 m σ₁ A_pass j ωT)) →
      BlockRec P A₀ (H.clock 0 * H.clock s.val) (trialSeq (I.cfg s i aux) st1 m σ₁ A_pass ωT Bs) 0 (k + 1)
        (boxQ A₀ (I.cfg s i aux)) (boxRa I s i) (327 * formClk (H.clock s.val))
        (tileFar (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) A_pass hA0 ρ₁ hρ (pCap P) I s i) := by
  obtain ⟨t₁, h₁, H₁⟩ := exists_rowRho_caps P₀ hA0 hCD hρ (tileLagC P₀) (tileDiagC P₀) one_pos B₀
  obtain ⟨X₀, t₂, -, h₂, H₂⟩ := blk_of_prestate_unif P₀ A_pass C_pre B₀
  obtain ⟨t₃, h₃, H₃⟩ := convFactor_small (rowParOf P₀ (schedC B₀) CD A_pass hC₀ hCD hA0) CH_nn hsp₀
    (pCap P₀)
  refine ⟨min (min t₁ (schedTstar B₀)) (min t₂ t₃), lt_min (lt_min h₁ (schedTstar_pos B₀)) (lt_min h₂ h₃), ?_⟩
  intro P hP hm hs CD' hCD' eCD H I s i aux hC hCsp Rv η X st1 m σ₁ Bs A₀ hIB ht hE hBs hA ωT k hk hg hpre
  subst hIB
  have ht1 := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htS := ht.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht2 := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht3 := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp := rowParOf_fld hP hm hC hA0 hCD hCD' eCD
  have hcap : pCap P = pCap P₀ := by
    unfold pCap
    rw [show P.C_r = P₀.C_r from congrArg Fld.C_r hP, show P.c_A = P₀.c_A from congrArg Fld.c_A hP]
  obtain ⟨eL, eG⟩ := tileLagC_fld hP hs
  have hKQ : (I.cfg s i aux).K_0 ⊆ (I.cfg s i aux).Q_0 :=
    (I.K0_sub_test s i aux).trans (enl_mono _ (Nat.le_add_right _ _))
  have ht0 := H.clock_pos s.val
  have hR6 : ∀ x, x ∉ (I.cfg s i aux).Q_0 → ∀ y ∈ (I.cfg s i aux).K_0,
      H.clock s.val ^ (-6 : ℝ) ≤ dR x y := fun x hx y hy => by
    have h1 : (ResetGeom.torusLinfDist H.L x y : ℝ) ≤ dR x y := by
      unfold dR; exact_mod_cast SchedInp.l1_ge_linf x y
    exact (I.notMem_Q0_linf s i aux hx (I.K0_sub_test s i aux hy)).trans h1
  have hcard : ((I.cfg s i aux).K_0.card : ℝ) ≤
      (rowK (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) (clkOf H s.val)).N :=
    (I.cfg s i aux).hK0_card
  have hkN : (k : ℝ) ≤ (rowK (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) (clkOf H s.val)).N := by
    refine le_trans (Nat.cast_le.2 (hk.trans ?_)) hcard
    have h1 := Finset.card_le_card (I.cfg s i aux).hslots_sub_K0
    rwa [List.toFinset_card_of_nodup (I.cfg s i aux).hslots_nodup] at h1
  have hsize := H₁ P hP hm CD' hCD' eCD I.B le_rfl hC (clkOf H s.val) ht1 _ _ _ k
    (I.cfg s i aux).K_0.card (by rw [← eL]) (tileDiagC_nn P hCsp) eG.le
    (Real.rpow_le_rpow_of_exponent_ge ht0 (H.clock_le_one s.val) (by norm_num : (-6 : ℝ) ≤ -5)) hkN hcard
  have hrow := tile_row_good hE hA0 hCsp rfl hρ hKQ hR6 hk hg.1
  have hcaps := trialCaps_good hE hA0 hCsp hρ hk hg.1
  have hsite := site_good hE hCsp hk hg.1
  have hfree := fun j (hj : j ≤ k) => (free_eq hg.1 hj).2.1
  have hF : ∀ j < k, PreFacts (I.cfg s i aux) A_pass C_pre
      (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ωT) := fun j hj => by
    have h1 := hpre j hj ⟨runTilePrefixK_unstopped_of_le _ st1 m σ₁ A_pass ωT hj.le hg.1,
      fun n hn => hg.2 n (hn.trans hj.le)⟩
    rw [hfree j hj.le]
    exact preFacts_of_condKI
      ⟨h1, runTilePrefixK_active_sub_passSet (I.cfg s i aux) st1 m σ₁ A_pass ωT j⟩
  have hBact : Bs.act = st1.activeSet := hBs.act_eq.trans (ofAcc_act _ _ _)
  have h0act : (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass 0 ωT)).act = st1.activeSet :=
    (ofAcc_act _ _ _).trans (init_act _ st1 m σ₁)
  have hconv := convStep_of_entry (σ₀ := σ₁) (A_pass := A_pass) (ω := ωT) hE.data.ok
    (fun v hv hva => hcaps.slot_one v hv hva)
    (fun x hx => (hcaps.coord 0 (Nat.zero_le _) x (by rw [h0act]; exact hx)).1) hBs
  have hD : 0 ≤ convD (rowK (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) CH_nn hCsp (clkOf H s.val)) := by
    obtain ⟨x, hx⟩ : Bs.act.Nonempty := by
      rw [hBact, ← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
      have h1 := hE.vol 11 le_rfl
      have h2 : (0 : ℝ) < H.L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
      have h3 : (0 : ℝ) < (H.L : ℝ) ^ 3 / 11 := by positivity
      have h4 : (0 : ℝ) ≤ ((I.cfg s i aux).K_0.card : ℝ) := Nat.cast_nonneg _
      linarith
    exact (norm_nonneg _).trans (hconv.diag x hx)
  have hDs : 4 * (pCap P ^ 2 * convD (rowK (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) CH_nn hCsp (clkOf H s.val))) ≤
        formClk (H.clock s.val) := by
    rw [hp, hcap]
    have h1 : ∀ (x : ℝ) (hx : 0 ≤ x), x = P₀.C_sp →
        4 * (pCap P₀ ^ 2 * convD (rowK (rowParOf P₀ (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
          (rowR (rowParOf P₀ (schedC I.B) CD A_pass hC hCD hA0) CH_nn hx (clkOf H s.val))) ≤
            formClk (H.clock s.val) := by
      rintro _ _ rfl
      exact H₃ (clkOf H s.val) ht3
    exact h1 _ hCsp hs
  have hfar : ∀ (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ), ∃ z : ℂ,
      ∑ j ∈ Finset.range k,
        (|stepFar (P := P) A₀ (I.cfg s i aux)
            (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ωT))
            (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass (j + 1) ωT)) f| +
          stepCross A₀ (I.cfg s i aux)
            (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ωT))
            (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass (j + 1) ωT)) f z) ≤
      tileFar (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) A_pass hA0 ρ₁ hρ (pCap P) I s i f v := by
    intro f v
    obtain ⟨z, hz⟩ := trial_far_cfg I s i aux (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) rfl hcaps
      le_rfl (fun j hj x hx => (hsite j hj x hx).1) (b := 0)
      (Ms := trialSeq (I.cfg s i aux) st1 m σ₁ A_pass ωT Bs) (fun n _ => by rw [Nat.zero_add]; rfl) f v
    simp only [Nat.zero_add] at hz
    exact ⟨z, hz⟩
  have key := trial_block_of I s i aux
    (fun st hst V hV => (H₂ P hP H s.val _ (I.cfg s i aux) st le_rfl ht2 hst V hV).dU) htS hcaps hA le_rfl hF
    (lnGood_free hg k le_rfl) (ρ := 1 * H.clock s.val ^ (Freedman.aStarPar / 2))
    (by have := Real.rpow_nonneg ht0.le (Freedman.aStarPar / 2); linarith)
    (fun j hj a ha hs => (hrow j hj a ha hs).trans hsize) hD hconv
    (fun x hx => conv_im hBs (mul_ne_zero (by
      rcases hE.masses x (hBact ▸ hx) with h | h <;> rw [h]
      exacts [one_ne_zero, P.hq0.ne']) ht0.ne'))
    (fun x hx => by
      rw [hBs.A_eq]
      exact norm_pos_iff.1 ((RunConst.m_pos _).trans_le (hE.data.ok.A_ge x (hBact ▸ hx))))
    (Cp := pCap P)
    (fun x hx => by
      have h1 := (hsite 0 (Nat.zero_le _) x (by rw [h0act, ← hBact]; exact hx)).1
      rw [abs_of_nonneg h1.1]; exact h1.2)
    (F := tileFar (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) A_pass hA0 ρ₁ hρ (pCap P) I s i)
    hfar
  refine blockRec_mono (mul_pos (H.clock_pos _) (H.clock_pos _)).le key ?_
  have h6 : formClk (H.clock s.val) = H.clock s.val ^ (Freedman.aStarPar / 2) := rfl
  rw [h6] at hDs ⊢
  linarith

end

end Anderson3D.OrdinaryTile.GapARetry
