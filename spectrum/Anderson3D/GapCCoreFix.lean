import Anderson3D.GapCCoreBlk
import Anderson3D.GapCCoreGap
import Anderson3D.GapTransInd
import Anderson3D.GapAPreTile
import Anderson3D.GapAExec2Loc
import Anderson3D.GapLocTrans

/-!
# Transfer stored → exact: the fixed data of the scheduled trials

* `guardIn_box` : the box of a tile contains the guard range of its slots.
* `SchedTrialFix` : `GapTrans.TrialFix` for one scheduled configuration, with the numbers of the stored run
  (abbreviation).
* `exists_trialFix` : **`TrialFix` for every scheduled tile and its retry**, with one row constant and below
  one clock threshold, from `TileFits` and smallness of `λ`. The threshold also gives `xAux P ≤ t⁻¹`. It
  depends on the numerical fields of `P₀`, the cascade cap and `A_pass`, not on `σ`.
* `exists_trialFix_run` : the same for all stages of a run, from the smallness conditions of the run only.
-/

namespace Anderson3D.GapCCore

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapTrans
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.OrdinaryTile.GapAPre
open Anderson3D.GapAUniform
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- **The box contains the guard range of every slot.** -/
theorem guardIn_box (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool) :
    GuardIn (I.cfg s k aux) (schedBox I s k) := fun x hx _ hz =>
  mem_enl.2 ⟨x, by rwa [← I.cfg_Qtile s k aux], hz.trans (boxR_guard I s k aux)⟩

/-- The row constants of the schedule depend on the numerical fields only. -/
lemma rowParOf_congr {P₀ P : ScaleParams} (hP : fld P = fld P₀) (hm : P.C_met = P₀.C_met) {CT Ap : ℝ} (hCT : 0 ≤ CT) (hAp : 0 ≤ Ap) :
    rowParOf P CT (rowCD P) Ap hCT (rowCD_nn P) hAp =
      rowParOf P₀ CT (rowCD P₀) Ap hCT (rowCD_nn P₀) hAp := by
  have e1 : P.c_r = P₀.c_r := congrArg Fld.c_r hP
  have e2 : P.C_r = P₀.C_r := congrArg Fld.C_r hP
  have e3 : P.c_A = P₀.c_A := congrArg Fld.c_A hP
  have e4 : P.C_A = P₀.C_A := congrArg Fld.C_A hP
  have hD : rowCD P = rowCD P₀ := by unfold rowCD cShift cAux; rw [e2, e4]
  unfold rowParOf
  simp only [e1, e2, e3, e4, hm, hD]

/-- `TrialFix` of one scheduled configuration with the numbers of the stored run: `X = t⁻¹`, precision
`4 t^5000`, comparison scale `t^4900`, cuts of width `t^6000` with `resetK c' t` levels. -/
abbrev SchedTrialFix (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool) (A η c' : ℝ)
    (hC : 0 ≤ schedC I.B) (hA0 : 0 ≤ A) : Prop :=
  TrialFix (I.cfg s k aux) (schedBox I s k) (H.clock s.val)⁻¹ (H.clock s.val ^ (4900 : ℕ))
    (4 * H.clock s.val ^ (5000 : ℕ)) η A (P.C_A + 3) ((cRows P + 1) * H.clock s.val ^ Freedman.aStarPar)
    (H.clock s.val ^ (-6 : ℝ)) (cascN I.B (H.clock s.val))
    (rowK (rowParOf P (schedC I.B) (rowCD P) A hC (rowCD_nn P) hA0) (clkOf H s.val))
    (H.clock s.val * (P.q * P.c_r / 2)) (H.clock s.val ^ 2) ((H.clock s.val)⁻¹ ^ 4)
    ((H.clock s.val)⁻¹ ^ 4) (H.clock s.val ^ (6000 : ℕ)) (resetK c' (H.clock s.val))
    (entBox (H.clock s.val))

/-- **Fixed data of the scheduled trials.** -/
theorem exists_trialFix (P₀ : ScaleParams) (B₀ : ℕ) {A : ℝ} (hA : 1 ≤ A) (hC₀ : 0 ≤ schedC B₀) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ P : ScaleParams, fld P = fld P₀ → P.C_met = P₀.C_met →
      P.C_sp = P₀.C_sp → P.M_aux = P₀.M_aux →
      ∀ (H : HorizonConfig P) (I : SchedInp P H), I.B = B₀ → ∀ s : Fin H.m, H.clock s.val ≤ t₀ →
      xAux P ≤ (H.clock s.val)⁻¹ ∧
      ∀ (hC : 0 ≤ schedC I.B) (hA0 : 0 ≤ A) {Rc : RunConst} {Rv η c' : ℝ}, 0 < c' → c' ≤ P.q * P.c_r →
      H.lam ≤ 1 → 4 * H.lam * (P.C_r + 1) ≤ 1 →
      ∀ (k : Fin (I.grid s).nT) (aux : Bool),
        TileFits (I.cfg s k aux) (rowK (rowParOf P (schedC I.B) (rowCD P) A hC (rowCD_nn P) hA0)
          (clkOf H s.val)) Rc A (P.C_A + 2) Rv η →
        SchedTrialFix I s k aux A η c' hC hA0 := by
  have hA0' : 0 ≤ A := by linarith
  have hCm : 0 ≤ 2 * P₀.C_met := mul_nonneg zero_le_two P₀.hCmet_pos.le
  obtain ⟨t₁, h1, h15, hnum⟩ := exists_entNum P₀ hCm
  obtain ⟨t₂, h2, -, hgap⟩ := exists_gapC P₀ hA
  obtain ⟨t₃, h3, hblk⟩ := exists_blkNum P₀
    (rowParOf P₀ (schedC B₀) (rowCD P₀) A hC₀ (rowCD_nn P₀) hA0') (cu := cRows P₀ + 1) hA0' B₀
  obtain ⟨t₄, h4, -, hsize⟩ := GapLoc.exists_sizeC P₀
  obtain ⟨t₅, h5, hfix⟩ := GapLoc.exists_fixOK B₀
  have hxa : 0 < |xAux P₀| + 1 := by positivity
  refine ⟨min (min (min t₁ t₂) (min t₄ t₅)) (min (min t₃ (entGeoT B₀)) (1 / (|xAux P₀| + 1))),
    lt_min (lt_min (lt_min h1 h2) (lt_min h4 h5))
      (lt_min (lt_min h3 (entGeoT_pos B₀)) (by positivity)), ?_⟩
  intro P hP hm hsp hau H I hIB s hs
  subst hIB
  simp only [le_min_iff] at hs
  obtain ⟨⟨⟨k1, k2⟩, k6, k7⟩, ⟨k3, k4⟩, k5⟩ := hs
  have ht := H.clock_pos s.val
  refine ⟨?_, fun hC hA0 {Rc Rv η c'} hc0 hc' hl hlr k aux hfit => ?_⟩
  · have e : xAux P = xAux P₀ := by unfold xAux; rw [hau, show P.C_A = P₀.C_A from congrArg Fld.C_A hP]
    rw [e]
    refine (le_abs_self _).trans ((le_add_of_nonneg_right zero_le_one).trans ?_)
    rw [le_inv_comm₀ hxa ht, ← one_div]; exact k5
  · have hp := rowParOf_congr hP hm hC hA0
    have hb := hblk P hP H s.val _ (I.cfg s k aux) rfl k3
    have hn := hnum P hP H s.val _ (I.cfg s k aux) (resetK c' (H.clock s.val)) k1
      (kc_resetK P hc0 hc' ht)
    have hu : cRows P = cRows P₀ := by unfold cRows; rw [hsp]
    obtain ⟨e1, e2⟩ := ent_scales ht (k1.trans h15)
    refine
      { small :=
          { size := hsize P hP H s.val _ (I.cfg s k aux) η k6 hfit.coord.eta hl hlr
            gap := hgap P hP H s.val _ (I.cfg s k aux) k2
            fix := hfix P H I s k aux rfl k7
            coord := hfit.coord
            rows := (show P.C_A + 2 + 1 = P.C_A + 3 by ring) ▸ hfit.rows
            L_big := hfit.L_big
            blk := ?_
            far := far_cfg I s k aux }
        num := ?_
        geo := entGeo_box I s k aux k4
        εδ := e1
        δX := e2
        guard := guardIn_box I s k aux }
    · rw [hp, hu]; exact hb
    · rw [← hm] at hn; exact hn

/-- **Fixed data of all scheduled trials of a run**: one `λ` and one clock, no state. The hypotheses are those
of `GapAPre.exists_stageStart` which do not involve the entering family. -/
theorem exists_trialFix_run (P₀ : ScaleParams) (B₀ : ℕ) {A : ℝ} (hA : 1 ≤ A) (hCsp₀ : 0 ≤ P₀.C_sp) :
    ∃ ℓ t₀ : ℝ, 0 < ℓ ∧ 0 < t₀ ∧ ∀ P : ScaleParams, fld P = fld P₀ → P.C_met = P₀.C_met →
      P.C_sp = P₀.C_sp → P.M_aux = P₀.M_aux → P.Nc = P₀.Nc →
      (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A → (2 * P.C_sp + 1) / min P.c_A 1 ≤ A →
      ∀ (H : HorizonConfig P) (I : SchedInp P H), I.B = B₀ → H.lam ≤ ℓ → H.clock 0 ≤ t₀ →
      (∀ s : Fin H.m, xAux P ≤ (H.clock s.val)⁻¹) ∧
      ∀ (hC : 0 ≤ schedC I.B) (hA0 : 0 ≤ A) {Rv η c' : ℝ}, 0 < c' → c' ≤ P.q * P.c_r → CoordSmall P H η →
      (∀ (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool),
        TileSmall (I.cfg s k aux) A (P.C_A + 3) ∧ ConvSmall (I.cfg s k aux) Rv η) →
      ∀ (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool), SchedTrialFix I s k aux A η c' hC hA0 := by
  have hA0' : 0 ≤ A := zero_le_one.trans hA
  have hC₀ : 0 ≤ schedC B₀ := zero_le_one.trans (one_le_schedC B₀)
  have hCr := C_r_pos P₀
  obtain ⟨t₁, h1, -, hrow⟩ := exists_rowSmall P₀ (schedC B₀) A hC₀ hA0' hCsp₀
  obtain ⟨t₂, h2, hclk⟩ := exists_tileClock P₀.d_col P₀.Nc (schedC B₀) A P₀.hd_col_pos hC₀ hA0'
  obtain ⟨t₃, h3, hF⟩ := exists_trialFix P₀ B₀ hA hC₀
  refine ⟨min 1 (1 / (4 * (P₀.C_r + 1))), min t₁ (min t₂ t₃), lt_min one_pos (by positivity),
    lt_min h1 (lt_min h2 h3), ?_⟩
  intro P hP hm hsp hau hNc hAg hAw H I hIB hl h0
  subst hIB
  have e1 : P.c_r = P₀.c_r := congrArg Fld.c_r hP
  have e2 : P.C_r = P₀.C_r := congrArg Fld.C_r hP
  have e3 : P.c_A = P₀.c_A := congrArg Fld.c_A hP
  have e4 : P.C_A = P₀.C_A := congrArg Fld.C_A hP
  have e7 : P.d_col = P₀.d_col := congrArg Fld.d_col hP
  have hCsp : 0 ≤ P.C_sp := by rw [hsp]; exact hCsp₀
  have hl1 : H.lam ≤ 1 := hl.trans (min_le_left _ _)
  have hl2 := hl.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hl2
  have hck : ∀ s : Fin H.m, H.clock s.val ≤ min t₁ (min t₂ t₃) := fun s =>
    (sched_clock_anti H (Nat.zero_le _)).trans h0
  refine ⟨fun s => (hF P hP hm hsp hau H I rfl s
    ((hck s).trans ((min_le_right _ _).trans (min_le_right _ _)))).1,
    fun hC hA0 {Rv η c'} hc0 hc' hcs hsm s k aux => ?_⟩
  have k1 := (hck s).trans (min_le_left _ _)
  have k2 := (hck s).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k3 := (hck s).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact (hF P hP hm hsp hau H I rfl s k3).2 hC hA0 hc0 hc' hl1 (by rw [e2]; linarith) k aux
    (tileFits_sched (hCsp := hCsp) (hrow P H s.val hCsp e1 e2 e3 e4 hm hsp k1)
      (hclk P _ e7 hNc (H.clock_pos s.val) k2) hA hAg hAw (rowCD_ge H s.val hl1) hcs k aux
      (hsm s k aux).1 (hsm s k aux).2)

end

end Anderson3D.GapCCore
