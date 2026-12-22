import Anderson3D.GapAJoinSweepRec
import Anderson3D.GapARetryRecFinal
import Anderson3D.GapAJoinBand

/-!
# Join, form records 8: the finished sweep, with one clock chosen before `σ`

* `exists_siteConst`: conversion constants with `SiteFit`, from `4 λ (C_r + 1) ≤ 1` and a small clock.
* **`exists_finBlocks`**: the record bounds `FinBlocks` of the tiles before a position `j`, with the error
  `327 formClk`, from `StageIn` and `BeforeIn` at `j`.
* `enC`: the constant of the form error. It depends on `w`, `m₀` and the bound of the broad constant.
* **`exists_energy_sched`**: `EnergyRecords` of the finished sweep. The constant does not depend on the
  clock, and the clock is chosen before `σ` and the horizon.
-/

namespace Anderson3D.GapAJoin

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.GapBIn Anderson3D.Multiscale Anderson3D.GapCLegal
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK PreFacts
open Anderson3D.OrdinaryTile.GapARetry
open AndersonTools TrialUpdates

noncomputable section

/-- **Conversion constants** below one clock, from `4 λ (C_r + 1) ≤ 1`. -/
theorem exists_siteConst (Cr cA : ℝ) (hCr : 0 ≤ Cr) (hcA : 0 < cA) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P) (s : ℕ), P.C_r = Cr → P.c_A = cA →
      H.lam ≤ 1 → 4 * H.lam * (P.C_r + 1) ≤ 1 → H.clock s ≤ t₀ →
      ∃ c : SiteConst, c.Ma = H.lam ∧ c.Cr = P.C_r + 1 ∧ c.m = P.c_A ∧ c.e = H.clock s ^ (5000 : ℕ) := by
  have hM : 0 < 2 * Cr + 4 := by linarith
  refine ⟨cA / (4 * (2 * Cr + 4)), by positivity, ?_⟩
  intro P H s h1 h2 hl1 hhalf ht
  have ht0 := H.clock_pos s
  have hlam := lam_nonneg' H
  rw [h1] at hhalf
  rw [le_div_iff₀ (by positivity)] at ht
  have he0 : 0 ≤ H.clock s ^ (5000 : ℕ) := pow_nonneg ht0.le _
  have he1 : H.clock s ^ (5000 : ℕ) ≤ H.clock s := by
    calc H.clock s ^ (5000 : ℕ) ≤ H.clock s ^ (1 : ℕ) :=
          pow_le_pow_of_le_one ht0.le (H.clock_le_one s) (by norm_num)
      _ = _ := pow_one _
  have hA : convA H.lam (Cr + 1) (H.clock s ^ (5000 : ℕ)) ≤ (2 * Cr + 4) * H.clock s ^ (5000 : ℕ) := by
    unfold convA; exact mul_le_mul_of_nonneg_right (by linarith) he0
  have hA1 := hA.trans (mul_le_mul_of_nonneg_left he1 hM.le)
  exact ⟨{ Ma := H.lam
           Cr := Cr + 1
           m := cA
           e := H.clock s ^ (5000 : ℕ)
           m_pos := hcA
           small := by linarith
           flip := by linarith }, rfl, by rw [h1], h2.symm, rfl⟩

/-- **The record bounds of the finished tiles before `j`**, below one clock chosen before `σ`, the horizon
and the stage. -/
theorem exists_finBlocks (P₀ : ScaleParams) (B₀ : ℕ) {A_pass : ℝ} (hA0 : 0 ≤ A_pass) {CD : ℝ}
    (hCD : 0 ≤ CD) (hCsp₀ : 0 ≤ P₀.C_sp) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams), P.c_r = P₀.c_r → P.C_r = P₀.C_r → P.c_A = P₀.c_A →
      P.C_A = P₀.C_A → P.C_met = P₀.C_met → P.C_sp = P₀.C_sp → P.w = P₀.w →
      ∀ (CD' : ℝ) (hCD' : 0 ≤ CD'), CD' = CD → ∀ (H : HorizonConfig P)
      (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord] (PrivVal : PrivCoord → Type)
      [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
      (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
      (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
      (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
      (ω : FullOmega H.L H.m PrivCoord PrivVal) (d : ∀ k, TileDecision (sched F A_pass signOf s) k)
      (st0 : GlobalStageState H.L) (ηs τ τ' hz : Torus3D H.L → Bool) (R₀ Rv η : ℝ)
      (hC : 0 ≤ schedC I.B) (hCsp : 0 ≤ P.C_sp) (j : ℕ),
      j ≤ (sched F A_pass signOf s).order.length → I.B = B₀ → H.clock s.val ≤ t₀ →
      StageIn I CD' A_pass R₀ Rv η hC hCD' hA0 hCsp s ηs st0 →
      BeforeIn F A_pass signOf s ω d st0 τ τ' hz j →
      FinBlocks F A_pass signOf s ω d st0 (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) hA0 327 j := by
  have hC₀ : 0 ≤ schedC B₀ := zero_le_one.trans (one_le_schedC B₀)
  obtain ⟨t₁, h1, hnum⟩ := exists_doneNum P₀ hCsp₀ hA0 hCD zero_lt_one B₀ hC₀
  obtain ⟨X, t₂, -, h2, hblk⟩ := blk_of_numbers A_pass (doneC (rowParOf P₀ (schedC B₀) CD A_pass hC₀ hCD hA0))
    B₀ P₀.hcA_pos P₀.hcr_pos (C_A_pos P₀) (C_r_pos P₀) P₀.hq0 P₀.hw_pos
  obtain ⟨t₃, h3, hsite⟩ := exists_siteConst P₀.C_r P₀.c_A (C_r_pos P₀).le P₀.hcA_pos
  refine ⟨min t₁ (min t₂ t₃), lt_min h1 (lt_min h2 h3), ?_⟩
  intro P e1 e2 e3 e4 e5 e6 e7 CD' hCD' eCD H PrivCoord _ _ PrivVal _ _ P_priv I pSite F signOf s ω d st0
    ηs τ τ' hz R₀ Rv η hC hCsp j hj hB hs hS h
  subst hB eCD
  have k1 := hs.trans (min_le_left _ _)
  have k2 := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have k3 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp : rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0 =
      rowParOf P₀ (schedC I.B) CD' A_pass hC₀ hCD hA0 := by
    unfold rowParOf; simp only [e1, e2, e3, e4, e5]
  have hq : P.q = P₀.q := by unfold ScaleParams.w at e7; linarith
  have hrow := hS.row
  rw [hp] at hrow
  have hN : DoneNum (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) hCsp hA0 0 zero_lt_one
      (clkOf H s.val) := by
    rw [hp]
    have h4 := hnum (clkOf H s.val) k1
    simp only [← e6] at h4
    exact h4 hrow
  obtain ⟨c, c1, c2, c3, c4⟩ := hsite P H s.val e2 e3 hS.lam hS.lam_r k3
  have ht0 := H.clock_pos s.val
  have hleg := hS.legal
  have hst : st0.t = H.clock s.val := by rw [hleg.t_eq, hS.stage]
  have hrS : ∀ i ∈ st0.activeSet, ‖(st0.site i).rStored‖ ≤ c.Cr := fun i hi => by
    have h1 := hleg.stored_prec i hi
    have h2 := (hleg.r_bounds i hi).2.2
    have h3 : st0.t ^ (5000 : ℕ) ≤ 1 := by rw [hst]; exact pow_le_one₀ ht0.le (H.clock_le_one _)
    have h4 := norm_sub_norm_le (st0.site i).rStored (st0.site i).rExact
    linarith [c2.ge]
  have hD0 := siteData_of_legal hleg c c1.ge (by linarith [c2.ge]) c3.le hrS
    (fun i hi => (hleg.stored_prec i hi).trans (by rw [hst]; exact c4.ge))
  rw [hst] at hD0
  have hP := sweepPath_before (ω := ω) (d := d) (st0 := st0) (τ := τ) (τ' := τ') (hz := hz)
    ((reportMag_le_lam H (s.val + 1)).trans c1.ge) (sched_valid F A_pass signOf s) hj
    (fun i hij => h.inv i hij.le (hij.le.trans hj)) h.alarm h.retry hD0
  intro a ha haj
  exact sweep_block hS h (C_pre := doneC (rowParOf P₀ (schedC I.B) CD' A_pass hC₀ hCD hA0))
    (fun i aux st hst V hV => (hblk P e3 e1 e4 e2 hq e7 H s.val _ (I.cfg s i aux) st le_rfl k2 hst V hV).dU)
    hN (by rw [hp]) hP haj ha

/-- **Constant of the form error of a sweep**: `4096` tiles per point, `327` for the tiles, `1` for the
far part. -/
def enC (w m₀ Chi₀ : ℝ) : ℝ := (schedNc * 327 + 1) * (4 * Chi₀ + 2 / (w * m₀))

lemma enC_pos {w m₀ Chi₀ : ℝ} (hw : 0 < w) (hm : 0 < m₀) (hC : 0 ≤ Chi₀) : 0 < enC w m₀ Chi₀ := by
  unfold enC; positivity

/-- **`EnergyRecords` of the finished sweep**, below one clock chosen before `σ` and the horizon, with a
constant that does not depend on this clock. -/
theorem exists_energy_sched (P₀ : ScaleParams) (B₀ : ℕ) (A_pass : ℝ) (hA : 1 ≤ A_pass)
    (hCsp₀ : 0 ≤ P₀.C_sp) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P),
      P.c_r = P₀.c_r → P.C_r = P₀.C_r → P.c_A = P₀.c_A → P.C_A = P₀.C_A → P.C_met = P₀.C_met →
      P.C_sp = P₀.C_sp → P.w = P₀.w → P.d_col = P₀.d_col → P.Nc = P₀.Nc →
      (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass →
      (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass → H.lam ≤ 1 → 4 * H.lam * (P.C_r + 1) ≤ 1 →
      ∀ (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord] (PrivVal : PrivCoord → Type)
        [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
        (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
        (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
        (ω : FullOmega H.L H.m PrivCoord PrivVal)
        (d : ∀ k, TileDecision (sched F A_pass signOf s) k) (st0 : GlobalStageState H.L)
        (Bf : StageBuffers P H) (Rv η : ℝ) (B N : ℕ) (τ τ' hz ηs : Torus3D H.L → Bool),
        I.B = B₀ → H.clock s.val ≤ t₀ → CoordSmall P H η → SweepRoomSmall P H (P.C_r + 1) Rv →
        (∀ k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧ ConvSmall (I.cfg s k aux) Rv η ∧
          ConvSmall (I.cfg s k aux) Rv (2 * η)) →
        BufferedLegal P H Bf s.val ηs st0 → CoordMargin Bf s.val η →
        (∀ v ∈ st0.activeSet, (st0.site v).clockIdx = s.val) →
        SweepTruth (sched F A_pass signOf s) ω st0 τ τ' hz →
        TrialsCommitted (sched F A_pass signOf s) ω d st0 →
        (∀ j (hj : j < (sched F A_pass signOf s).order.length),
          GapLoc.TileSound (sched F A_pass signOf s) ω
            (prefixAccM (sched F A_pass signOf s) ω d st0 j)
            (sched F A_pass signOf s).order[j] (d (sched F A_pass signOf s).order[j])) →
        MetricSweep (sched F A_pass signOf s) ω d st0 B N →
        ∀ Chi Chi₀ C_e : ℝ, 0 ≤ Chi → Chi ≤ Chi₀ → enC P.w ((P.c_r / P.C_A) ^ 2) Chi₀ ≤ C_e →
          EnergyRecords P st0 (sweepN (sched F A_pass signOf s) d)
            (sweepSeq (sched F A_pass signOf s) ω d st0) Chi ((P.c_r / P.C_A) ^ 2)
            (C_e * formClk (H.clock s.val)) := by
  have hA0 : 0 ≤ A_pass := zero_le_one.trans hA
  have hC₀ : 0 ≤ schedC B₀ := zero_le_one.trans (one_le_schedC B₀)
  have hPm : 0 ≤ pCap P₀ := div_nonneg (C_r_pos P₀).le P₀.hcA_pos.le
  obtain ⟨t₁, h1, -, hrow⟩ := exists_rowSmall P₀ (schedC B₀) A_pass hC₀ hA0 hCsp₀
  obtain ⟨t₂, h2, hclk⟩ := exists_tileClock P₀.d_col P₀.Nc (schedC B₀) A_pass P₀.hd_col_pos hC₀ hA0
  obtain ⟨t₃, h3, hfin⟩ := exists_finBlocks P₀ B₀ hA0 (rowCD_nn P₀) hCsp₀
  obtain ⟨t₄, h4, hfar⟩ := exists_far_sched (rowParOf P₀ (schedC B₀) (rowCD P₀) A_pass hC₀ (rowCD_nn P₀) hA0)
    B₀ rfl A_pass hA0 0 zero_lt_one hPm one_pos
  refine ⟨min (min t₁ t₂) (min (min t₃ t₄) (schedTstar B₀)),
    lt_min (lt_min h1 h2) (lt_min (lt_min h3 h4) (schedTstar_pos B₀)), ?_⟩
  intro P H e1 e2 e3 e4 e5 e6 e7 e8 e9 hAg hAw hlam hhalf PrivCoord _ _ PrivVal _ _ P_priv I pSite F signOf
    s ω d st0 Bf Rv η B N τ τ' hz ηs hIB hs hcs hrm hsm hb hm hck hT hCm hSound hM Chi Chi₀ C_e hChi hChi₀ hCe
  subst hIB
  have k1 := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have k2 := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have k3 := hs.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have k4 := hs.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have k5 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCsp : 0 ≤ P.C_sp := by rw [e6]; exact hCsp₀
  have hCDe : rowCD P = rowCD P₀ := by unfold rowCD cShift cAux; rw [e2, e4]
  have hp : rowParOf P (schedC I.B) (rowCD P) A_pass hC₀ (rowCD_nn P) hA0 =
      rowParOf P₀ (schedC I.B) (rowCD P₀) A_pass hC₀ (rowCD_nn P₀) hA0 := by
    unfold rowParOf; simp only [e1, e2, e3, e4, e5, hCDe]
  have hPme : pCap P = pCap P₀ := by unfold pCap; rw [e2, e3]
  have hS : StageIn I (rowCD P) A_pass (P.C_r + 1) Rv η hC₀ (rowCD_nn P) hA0 hCsp s ηs st0 :=
    { row := hrow P H s.val hCsp e1 e2 e3 e4 e5 e6 k1
      clock := k5
      tile := hclk P _ e8 e9 (H.clock_pos s) k2
      A_ge := hA
      A_diag := hAg
      A_pair := hAw
      lam := hlam
      lam_r := hhalf
      shift := rowCD_ge H s.val hlam
      coord := hcs
      room := hrm
      small := hsm
      legal := hb.legal
      stage := hb.stage_eq
      sites := stageSites_of_buffered hb hm hck hT.entry_aux }
  have hbf : BeforeIn F A_pass signOf s ω d st0 τ τ' hz (sched F A_pass signOf s).order.length :=
    ⟨hT, fun i hi _ => hSound i hi, fun i hi _ => hCm.retry _, d, B, N, hM⟩
  have hblk := hfin P e1 e2 e3 e4 e5 e6 e7 (rowCD P) (rowCD_nn P) hCDe H PrivCoord PrivVal P_priv I pSite F
    signOf s ω d st0 ηs τ τ' hz (P.C_r + 1) Rv η hC₀ hCsp _ le_rfl rfl k3 hS hbf
  obtain ⟨δ, hδ, hδ1, hsum⟩ := hfar P H I s rfl k4
  have hx := formClk_pos (H.clock_pos s.val)
  have hm₀ : 0 < (P.c_r / P.C_A) ^ 2 := pow_pos (div_pos P.hcr_pos (C_A_pos P)) 2
  have key : ∀ e : ℕ → Fin (I.grid s).nT,
      (∀ (a : ℕ) (ha : a < (sched F A_pass signOf s).order.length),
        e a = (sched F A_pass signOf s).order[a]) →
      EnergyRecords P st0 (sweepN (sched F A_pass signOf s) d) (sweepSeq (sched F A_pass signOf s) ω d st0)
        Chi ((P.c_r / P.C_A) ^ 2) (enC P.w ((P.c_r / P.C_A) ^ 2) Chi₀ * formClk (H.clock s.val)) := by
    intro e he
    have hinj : Set.InjOn e (Finset.range (sched F A_pass signOf s).order.length : Set ℕ) := by
      intro x hx y hy hxy
      have hx' := Finset.mem_range.1 (Finset.mem_coe.1 hx)
      have hy' := Finset.mem_range.1 (Finset.mem_coe.1 hy)
      rw [he x hx', he y hy'] at hxy
      exact ((sched_valid F A_pass signOf s).order_nodup.getElem_inj_iff).1 hxy
    refine blocks_energyRecords I s k5 hb.legal.t0_eq (by rw [hb.legal.t_eq, hb.stage_eq])
      (bd := sweepBd (sched F A_pass signOf s) d) (N := (sched F A_pass signOf s).order.length)
      (by unfold sweepBd; rfl) sweepBd_mono rfl hinj (fun _ => false) (by norm_num) hChi hChi₀ hm₀ hδ hδ1
      (Fa := fun a => tileFar (rowParOf P (schedC I.B) (rowCD P) A_pass hC₀ (rowCD_nn P) hA0) A_pass hA0 0
        zero_lt_one (pCap P) I s (e a)) (fun a ha => ?_) (fun f v => ?_)
    · rw [he a ha]; exact hblk a ha ha
    · rw [hp, hPme]; exact hsum _ e hinj (fun _ => false) st0.activeSet f v
  have hres := key (fun a => if ha : a < (sched F A_pass signOf s).order.length then
    (sched F A_pass signOf s).order[a] else (I.grid s).tileOf 0) fun a ha => dite_eq_left ha
  exact GapARetry.energyRecords_mono hres (mul_le_mul_of_nonneg_right hCe hx.le)

end

end Anderson3D.GapAJoin
