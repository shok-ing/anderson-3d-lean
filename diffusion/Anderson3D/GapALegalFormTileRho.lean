import Anderson3D.GapALegalFormTileSum
import Anderson3D.GapALegalFormRowOut
import Anderson3D.GapAPreCapsRun

/-!
# Part A, O2: the row bound has a power of the clock, and the per-tile energy without it

* `rowRhoC`, **`exists_rowRho_small`**: below one clock, `rowRho ≤ rowRhoC * t ^ aStarPar` for the
  explicit far constants `farK`, whenever the change of the lag is at most `Cu t ^ aStarPar`.
* `exists_rowRho_form`: hence `rowRho ≤ ε * t ^ (aStarPar / 2)`.
* `exists_rowRho_outer_at`: the same for the row bound `tile_row_bound_outer` of a finished tile.
* `tile_row_good`: the row bound up to an unstopped prefix of a trial, from `TileEntry`.
* **`tile_rec_le_entry`**: the energy record of a scheduled tile at a good prefix, from `TileEntry` and
  the prestate condition at the prefixes before; the far part is a hypothesis.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapAL Anderson3D.OrdinaryTile.GapAPre
open AndersonTools TrialUpdates Filter
open scoped Topology

noncomputable section

/-! ## 1. Size of the row bound -/

/-- Constant of the row bound. -/
def rowRhoC (p : RowPar) (Cu G Pm Cr : ℝ) : ℝ :=
  Pm * Cu + 2 * ((Cr * G) ^ 2 + (Pm * (p.CA * G + (p.Cr + p.Cr / p.cA))) ^ 2) + 1

lemma zsum_dbl {ν : ℝ} (hν : 0 < ν) : Zsum (2 * ν) ≤ Zsum ν := by
  have h1 : Real.exp (-(2 * ν / 2)) ≤ Real.exp (-(ν / 2)) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-(ν / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h3 : 12 / (2 * ν) ≤ 12 / ν := div_le_div_of_nonneg_left (by norm_num) hν (by linarith)
  have h4 : 0 ≤ 12 / (2 * ν) := by positivity
  unfold Zsum
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by linarith)
    (by linarith)

/-- The prefactor of the exponentially small part. -/
lemma expG_rowRho (p : RowPar) {A_pass : ℝ} (hA : 0 ≤ A_pass) {ρ₁ : ℝ} (hρ : ρ₁ < 1) (Pm : ℝ) :
    ExpG fun t => (rowK p t).N * (Pm ^ 2 * (4 * (farK (rowK p t) A_pass hA ρ₁ hρ).κ ^ 2) *
      ((rowK p t).N * ((rowK p t).N * Zsum (rowK p t).ν))) := by
  have h1 := ExpG.const (c := 1) zero_le_one
  have h2 := ExpG.const (c := 2) zero_le_two
  have h4 := ExpG.const (c := 4) (by norm_num)
  have hg := expG_g p
  have hZ := expG_Z p
  have hZ' : ExpG fun t => Zsum ((rowK p t).c / 48) := by
    refine hZ.mono fun t => ?_
    have hν := (rowK p t).ν_pos
    have e : (rowK p t).c / 48 = 2 * (rowK p t).ν := by unfold RowConst.ν; ring
    rw [e]
    exact ⟨(Zsum_pos (by linarith)).le, zsum_dbl hν⟩
  have hMA : ExpG fun t => (rowK p t).M_A := ExpG.const p.CA_nn
  have hCρ : ExpG fun t => (rowK p t).C_ρ :=
    ExpG.const (add_nonneg p.Cr_nn (div_nonneg p.Cr_nn p.cA_pos.le))
  have hBD : ExpG fun t => 2 * (rowK p t).B_D := h2.mul (ExpG.const p.CD_nn)
  have hAo : ExpG fun _ => 2 * A_pass := ExpG.const (by positivity)
  have hN : ExpG fun t => (rowK p t).N :=
    (ExpG.const p.CT_nn).mul (ExpG.rpow_neg (by norm_num : (0 : ℝ) ≤ 40))
  have hcG : ExpG fun t => (farK (rowK p t) A_pass hA ρ₁ hρ).cG :=
    (hBD.add ((hBD.pow 2).mul hAo)).mul (hg.pow 2)
  have hκ : ExpG fun t => (farK (rowK p t) A_pass hA ρ₁ hρ).κ :=
    (hMA.mul (hg.add (hcG.mul (h1.add (hZ'.pow 2))))).add hCρ
  exact hN.mul (((ExpG.const (sq_nonneg Pm)).mul (h4.mul (hκ.pow 2))).mul (hN.mul (hN.mul hZ)))

/-- **The row bound is a constant times `t ^ aStarPar`** below one clock. The caps `G` of the diagonal
and `Cu` of the lag are constants; the far constants of size `1 / t` occur in the exponentially small
term only. -/
theorem exists_rowRho_small (p : RowPar) {A_pass : ℝ} (hA : 0 ≤ A_pass) {ρ₁ : ℝ} (hρ : ρ₁ < 1)
    {Cu G Pm Cr : ℝ} (hPm : 0 ≤ Pm) (hCr : 0 ≤ Cr) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : Clk, (t : ℝ) ≤ t₀ → ∀ (u g R : ℝ) (kM NK : ℕ),
      u ≤ Cu * (t : ℝ) ^ Freedman.aStarPar → 0 ≤ g → g ≤ G → (t : ℝ) ^ (-5 : ℝ) ≤ R →
      (kM : ℝ) ≤ (rowK p t).N → (NK : ℝ) ≤ (rowK p t).N →
      rowRho (farK (rowK p t) A_pass hA ρ₁ hρ) t u g Pm Cr (rowK p t).ν R kM NK ≤
        rowRhoC p Cu G Pm Cr * (t : ℝ) ^ Freedman.aStarPar := by
  have hc0 := p.c₀_pos
  have key := (expG_rowRho p hA hρ Pm).tail (c := p.c₀ / 96) (by positivity) Freedman.aStarPar
  obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 key
  refine ⟨t₀, ht₀, fun t ht u g R kM NK hu hg0 hgG hR hkM hNK => ?_⟩
  have f1 := hsub ⟨t.2.1, ht⟩ t.2
  have ht0 : (0 : ℝ) < t := t.2.1
  have hx : (t : ℝ) ≤ (t : ℝ) ^ Freedman.aStarPar := by
    conv_lhs => rw [← Real.rpow_one (t : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 t.2.2 (by
      unfold Freedman.aStarPar Freedman.sPar; norm_num)
  have hν := (rowK p t).ν_pos
  have hexp : Real.exp (-((rowK p t).ν * R)) ≤ Real.exp (-(p.c₀ / 96 * (t : ℝ) ^ (-4 : ℝ))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hR hν.le)
    have e6 : (t : ℝ) ^ (-4 : ℝ) = t * (t : ℝ) ^ (-5 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one (t : ℝ)]
      rw [← Real.rpow_add ht0]; norm_num
    rw [e6]
    change _ = p.c₀ * t / 96 * (t : ℝ) ^ (-5 : ℝ)
    ring
  have hZ := (Zsum_pos hν).le
  have hN := (rowK p t).hN
  have hκ := sq_nonneg (farK (rowK p t) A_pass hA ρ₁ hρ).κ
  have h3 : (kM : ℝ) * (Pm ^ 2 * (4 * (farK (rowK p t) A_pass hA ρ₁ hρ).κ ^ 2) *
      (NK * (Real.exp (-((rowK p t).ν * R)) * (NK * Zsum (rowK p t).ν)))) ≤
      (t : ℝ) ^ Freedman.aStarPar := by
    refine le_trans ?_ f1
    calc _ ≤ (rowK p t).N * (Pm ^ 2 * (4 * (farK (rowK p t) A_pass hA ρ₁ hρ).κ ^ 2) *
          ((rowK p t).N * (Real.exp (-(p.c₀ / 96 * (t : ℝ) ^ (-4 : ℝ))) *
            ((rowK p t).N * Zsum (rowK p t).ν)))) := by gcongr
      _ = _ := by ring
  have h1 : Pm * u ≤ Pm * Cu * (t : ℝ) ^ Freedman.aStarPar := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu hPm
  have hCρ : 0 ≤ p.Cr + p.Cr / p.cA := add_nonneg p.Cr_nn (div_nonneg p.Cr_nn p.cA_pos.le)
  have hCA := p.CA_nn
  have h2 : 2 * (t : ℝ) * ((Cr * g) ^ 2 + (Pm * (p.CA * g + (p.Cr + p.Cr / p.cA))) ^ 2) ≤
      2 * ((Cr * G) ^ 2 + (Pm * (p.CA * G + (p.Cr + p.Cr / p.cA))) ^ 2) *
        (t : ℝ) ^ Freedman.aStarPar := by
    have h5 : (Cr * g) ^ 2 + (Pm * (p.CA * g + (p.Cr + p.Cr / p.cA))) ^ 2 ≤
        (Cr * G) ^ 2 + (Pm * (p.CA * G + (p.Cr + p.Cr / p.cA))) ^ 2 := by gcongr
    have h4 := mul_le_mul hx h5 (by positivity) (ht0.le.trans hx)
    linarith
  unfold rowRho rowRhoC
  rw [add_mul, add_mul, one_mul]
  exact add_le_add (add_le_add h1 h2) h3

/-- **The row bound is below the clock factor of the form errors**, with any constant. -/
theorem exists_rowRho_form (p : RowPar) {A_pass : ℝ} (hA : 0 ≤ A_pass) {ρ₁ : ℝ} (hρ : ρ₁ < 1)
    {Cu G Pm Cr : ℝ} (hPm : 0 ≤ Pm) (hCr : 0 ≤ Cr) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : Clk, (t : ℝ) ≤ t₀ → ∀ (u g R : ℝ) (kM NK : ℕ),
      u ≤ Cu * (t : ℝ) ^ Freedman.aStarPar → 0 ≤ g → g ≤ G → (t : ℝ) ^ (-5 : ℝ) ≤ R →
      (kM : ℝ) ≤ (rowK p t).N → (NK : ℝ) ≤ (rowK p t).N →
      rowRho (farK (rowK p t) A_pass hA ρ₁ hρ) t u g Pm Cr (rowK p t).ν R kM NK ≤
        ε * (t : ℝ) ^ (Freedman.aStarPar / 2) := by
  obtain ⟨t₁, h₁, H₁⟩ := exists_rowRho_small p hA hρ (Cu := Cu) (G := G) hPm hCr
  have hs : (0 : ℝ) < Freedman.aStarPar / 2 := by
    unfold Freedman.aStarPar Freedman.sPar; norm_num
  obtain ⟨t₂, h₂, H₂⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (clk_pow_small hs (ε := ε / (|rowRhoC p Cu G Pm Cr| + 1)) (by positivity))
  refine ⟨min t₁ t₂, lt_min h₁ h₂, fun t ht u g R kM NK hu hg0 hgG hR hkM hNK => ?_⟩
  refine (H₁ t (ht.trans (min_le_left _ _)) u g R kM NK hu hg0 hgG hR hkM hNK).trans ?_
  have ht0 : (0 : ℝ) < t := t.2.1
  have h3 : (t : ℝ) ^ (Freedman.aStarPar / 2) ≤ ε / (|rowRhoC p Cu G Pm Cr| + 1) :=
    H₂ ⟨ht0, ht.trans (min_le_right _ _)⟩
  have hy := Real.rpow_nonneg ht0.le (Freedman.aStarPar / 2)
  have e : (t : ℝ) ^ Freedman.aStarPar =
      (t : ℝ) ^ (Freedman.aStarPar / 2) * (t : ℝ) ^ (Freedman.aStarPar / 2) := by
    rw [← Real.rpow_add ht0]; congr 1; ring
  rw [le_div_iff₀ (by positivity)] at h3
  rw [e, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hy
  have h4 := mul_le_mul_of_nonneg_right (le_abs_self (rowRhoC p Cu G Pm Cr)) hy
  linarith

/-! ## 2. The current tile -/

/-- Constant of the change of the lag. -/
def tileLagC (P : ScaleParams) : ℝ := 2 * (cRows P + 1 + 2 + (P.C_r + P.C_r / P.c_A))

/-- Cap of the diagonal of the inverse. -/
def tileDiagC (P : ScaleParams) : ℝ := (tileLagC P + (P.C_r + P.C_r / P.c_A)) / P.c_A

lemma rhoC_nn (P : ScaleParams) : 0 ≤ P.C_r + P.C_r / P.c_A :=
  add_nonneg (C_r_pos P).le (div_nonneg (C_r_pos P).le P.hcA_pos.le)

lemma tileDiagC_nn (P : ScaleParams) (hsp : 0 ≤ P.C_sp) : 0 ≤ tileDiagC P := by
  have h1 := rhoC_nn P
  have h2 : 0 ≤ cRows P := by unfold cRows; linarith
  unfold tileDiagC tileLagC
  exact div_nonneg (by linarith) P.hcA_pos.le

section Good

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {K : RowConst} {Rc : RunConst} {A_pass Rv η X : ℝ}
  {σ₀ : Torus3D H.L → Bool} {st1 : GlobalStageState H.L} {m : Torus3D H.L → ℝ}
  {ω : TileOmega P H T} {kM : ℕ}

/-- **The row bound up to an unstopped prefix**, from the entry facts of the trial. -/
theorem tile_row_good (h : TileEntry T K Rc A_pass Rv η X σ₀ st1 m) (hA : 0 ≤ A_pass)
    (hsp : 0 ≤ P.C_sp) (hKρ : K.C_ρ = P.C_r + P.C_r / P.c_A) {ρ₁ : ℝ} (hρ : ρ₁ < 1)
    (hKQ : T.K_0 ⊆ T.Q_0) {R : ℝ} (hR : ∀ x, x ∉ T.Q_0 → ∀ z ∈ T.K_0, R ≤ dR x z)
    (hkM : kM ≤ T.numSlots)
    (hstop : (runTilePrefixK T (passSet T st1) st1 m σ₀ A_pass kM ω).stopped = false) :
    ∀ j ≤ kM, ∀ a, 0 < tilePortMass2 T (runTileFreeM T st1 m σ₀ A_pass j ω) a →
      portSite T a ∉ T.slotList →
      |tileRow T (runTileFreeM T st1 m σ₀ A_pass j ω) a -
        tileRow T (runTileFreeM T st1 m σ₀ A_pass 0 ω) a| ≤
          rowRho (farK K A_pass hA ρ₁ hρ) T.t (tileLagC P * T.t ^ Freedman.aStarPar) (tileDiagC P)
            (P.C_r / P.c_A) P.C_r K.ν R kM T.K_0.card := by
  have hcaps := trialCaps_good h hA hsp hρ hkM hstop
  have hL : 3 ≤ H.L := by have := h.fits.L_big; omega
  have hsite := site_good h hsp hkM hstop
  have ht1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one T.t_pos.le (H.clock_le_one s) (by
    unfold Freedman.aStarPar Freedman.sPar; norm_num)
  have hCρ := rhoC_nn P
  have hcr : 0 ≤ cRows P := by unfold cRows; linarith
  refine tile_row_bound hL hcaps hKQ K.ν_pos
    (show K.c / 48 = 2 * K.ν by unfold RowConst.ν; ring) hR (fun k hk x _ _ hx => ?_)
    (fun k hk x _ _ hx => ?_) (fun k hk x hx => (hsite k hk x hx).1) (fun k hk x hx => (hsite k hk x hx).2)
  · have h1 : (ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).A x *
        (ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).res x x =
          (ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).U x +
            (ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).rho x := by rw [MassState.U_eq]; ring
    have h2 := congrArg norm h1
    rw [norm_mul] at h2
    have h3 := norm_add_le ((ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).U x)
      ((ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).rho x)
    have h4 := lag_good h hsp hkM hstop k hk x hx
    have h5 : ‖(ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).rho x‖ ≤ K.C_ρ := (hcaps.coord k hk x hx).2
    have h6 : P.c_A ≤ ‖(ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).A x‖ := by
      rw [show (ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).act = _ from ofAcc_act _ _ _] at hx
      rw [ofExec_A hx]
      exact ((core_free h hkM hstop hsp hk).siteOK x (Finset.mem_filter.1 hx).2).A_lo
    rw [hKρ] at h4 h5
    unfold tileDiagC tileLagC
    rw [le_div_iff₀ P.hcA_pos, mul_comm]
    refine (mul_le_mul_of_nonneg_right h6 (norm_nonneg _)).trans ?_
    have h7 := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ cRows P + 1 + 2 + (P.C_r + P.C_r / P.c_A) by
      linarith)
    linarith
  · have h1 := lagChange_good h hsp hkM hstop k hk x hx
    rw [hKρ] at h1
    exact h1

end Good

/-! ## 3. One clock for all cascade caps, at fixed parameters -/

/-- One clock for the row bound at all cascade caps up to `B`. -/
theorem exists_rowRho_caps_at (P : ScaleParams) {A_pass : ℝ} (hA0 : 0 ≤ A_pass) {CD : ℝ} (hCD : 0 ≤ CD)
    {ρ₁ : ℝ} (hρ : ρ₁ < 1) (Cu G : ℝ) {ε : ℝ} (hε : 0 < ε) (B : ℕ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ b ≤ B, ∀ (hC : 0 ≤ schedC b) (t : Clk), (t : ℝ) ≤ t₀ →
      ∀ (u g R : ℝ) (kM NK : ℕ), u ≤ Cu * (t : ℝ) ^ Freedman.aStarPar → 0 ≤ g → g ≤ G →
      (t : ℝ) ^ (-5 : ℝ) ≤ R →
      (kM : ℝ) ≤ (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t).N →
      (NK : ℝ) ≤ (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t).N →
      rowRho (farK (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t) A_pass hA0 ρ₁ hρ) t u g
        (P.C_r / P.c_A) P.C_r (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t).ν R kM NK ≤
          ε * (t : ℝ) ^ (Freedman.aStarPar / 2) := by
  have hPm : 0 ≤ P.C_r / P.c_A := div_nonneg (C_r_pos P).le P.hcA_pos.le
  have one := fun b => exists_rowRho_form
    (rowParOf P (schedC b) CD A_pass (zero_le_one.trans (one_le_schedC b)) hCD hA0) hA0 hρ
    (Cu := Cu) (G := G) hPm (C_r_pos P).le hε
  induction B with
  | zero =>
    obtain ⟨t₀, h0, h1⟩ := one 0
    refine ⟨t₀, h0, fun b hb hC => ?_⟩
    obtain rfl := Nat.le_zero.1 hb
    exact h1
  | succ B ih =>
    obtain ⟨t₁, h1, H1⟩ := ih
    obtain ⟨t₀, h0, H0⟩ := one (B + 1)
    refine ⟨min t₁ t₀, lt_min h1 h0, fun b hb hC t ht => ?_⟩
    rcases Nat.lt_or_ge B b with h2 | h2
    · obtain rfl : b = B + 1 := by omega
      exact H0 t (ht.trans (min_le_right _ _))
    · exact H1 b h2 hC t (ht.trans (min_le_left _ _))

/-! ## 4. The finished tiles -/

/-- The prefactor of the lag change off the tested rows. -/
lemma expG_outerU (p : RowPar) {A_pass : ℝ} (hA : 0 ≤ A_pass) {ρ₁ : ℝ} (hρ : ρ₁ < 1) :
    ExpG fun t => (rowK p t).N * ((rowK p t).M_A * ((farK (rowK p t) A_pass hA ρ₁ hρ).cG *
      (rowK p t).N ^ 2)) := by
  have h2 := ExpG.const (c := 2) zero_le_two
  have hBD : ExpG fun t => 2 * (rowK p t).B_D := h2.mul (ExpG.const p.CD_nn)
  have hAo : ExpG fun _ => 2 * A_pass := ExpG.const (by positivity)
  have hN : ExpG fun t => (rowK p t).N :=
    (ExpG.const p.CT_nn).mul (ExpG.rpow_neg (by norm_num : (0 : ℝ) ≤ 40))
  have hcG : ExpG fun t => (farK (rowK p t) A_pass hA ρ₁ hρ).cG :=
    (hBD.add ((hBD.pow 2).mul hAo)).mul ((expG_g p).pow 2)
  exact hN.mul ((ExpG.const p.CA_nn).mul (hcG.mul (hN.pow 2)))

/-- **Change of the lags during a finished tile**: at most `3 t ^ aStarPar` below one clock. -/
theorem exists_outerU_small (p : RowPar) {A_pass : ℝ} (hA : 0 ≤ A_pass) {ρ₁ : ℝ} (hρ : ρ₁ < 1) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : Clk, (t : ℝ) ≤ t₀ → ∀ (R : ℝ) (n NK : ℕ), (t : ℝ) ^ (-5 : ℝ) ≤ R →
      (n : ℝ) ≤ (rowK p t).N → (NK : ℝ) ≤ (rowK p t).N →
      outerU (farK (rowK p t) A_pass hA ρ₁ hρ) t R n NK ≤ 3 * (t : ℝ) ^ Freedman.aStarPar := by
  have hc0 := p.c₀_pos
  have key := (expG_outerU p hA hρ).tail (c := p.c₀ / 48) (by positivity) Freedman.aStarPar
  obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 key
  refine ⟨t₀, ht₀, fun t ht R n NK hR hn hNK => ?_⟩
  have f1 := hsub ⟨t.2.1, ht⟩ t.2
  have ht0 : (0 : ℝ) < t := t.2.1
  have hx : (t : ℝ) ^ Freedman.sPar ≤ (t : ℝ) ^ Freedman.aStarPar :=
    Real.rpow_le_rpow_of_exponent_ge ht0 t.2.2 (by
      unfold Freedman.aStarPar Freedman.sPar; norm_num)
  have hν : 0 < (farK (rowK p t) A_pass hA ρ₁ hρ).ν := (farK (rowK p t) A_pass hA ρ₁ hρ).ν_pos
  have hR0 : 0 ≤ R := (Real.rpow_nonneg ht0.le _).trans hR
  have hexp : Real.exp (-((farK (rowK p t) A_pass hA ρ₁ hρ).ν * R)) ^ 2 ≤
      Real.exp (-(p.c₀ / 48 * (t : ℝ) ^ (-4 : ℝ))) := by
    have h1 : Real.exp (-((farK (rowK p t) A_pass hA ρ₁ hρ).ν * R)) ^ 2 ≤
        Real.exp (-((farK (rowK p t) A_pass hA ρ₁ hρ).ν * R)) :=
      pow_le_of_le_one (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hν.le hR0))) two_ne_zero
    refine h1.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hR hν.le)
    have e6 : (t : ℝ) ^ (-4 : ℝ) = t * (t : ℝ) ^ (-5 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one (t : ℝ)]
      rw [← Real.rpow_add ht0]; norm_num
    rw [e6]
    change _ = p.c₀ * t / 48 * (t : ℝ) ^ (-5 : ℝ)
    ring
  have hN := (rowK p t).hN
  have hMA := (rowK p t).hMA
  have hcG := (farK (rowK p t) A_pass hA ρ₁ hρ).cG_nn
  have h3 : (n : ℝ) * ((rowK p t).M_A * ((farK (rowK p t) A_pass hA ρ₁ hρ).cG *
      (NK * Real.exp (-((farK (rowK p t) A_pass hA ρ₁ hρ).ν * R))) ^ 2)) ≤
      (t : ℝ) ^ Freedman.aStarPar := by
    refine le_trans ?_ f1
    rw [mul_pow]
    calc _ ≤ (rowK p t).N * ((rowK p t).M_A * ((farK (rowK p t) A_pass hA ρ₁ hρ).cG *
          ((rowK p t).N ^ 2 * Real.exp (-(p.c₀ / 48 * (t : ℝ) ^ (-4 : ℝ)))))) := by gcongr
      _ = _ := by ring
  unfold outerU
  refine (add_le_add (mul_le_mul_of_nonneg_left hx zero_le_two) h3).trans (le_of_eq ?_)
  ring

/-- `exists_outerU_small` with one clock for all cascade caps up to `B`. -/
theorem exists_outerU_caps_at (P : ScaleParams) {A_pass : ℝ} (hA0 : 0 ≤ A_pass) {CD : ℝ} (hCD : 0 ≤ CD)
    {ρ₁ : ℝ} (hρ : ρ₁ < 1) (B : ℕ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ b ≤ B, ∀ (hC : 0 ≤ schedC b) (t : Clk), (t : ℝ) ≤ t₀ →
      ∀ (R : ℝ) (n NK : ℕ), (t : ℝ) ^ (-5 : ℝ) ≤ R →
      (n : ℝ) ≤ (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t).N →
      (NK : ℝ) ≤ (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t).N →
      outerU (farK (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t) A_pass hA0 ρ₁ hρ) t R n NK ≤
        3 * (t : ℝ) ^ Freedman.aStarPar := by
  have one := fun b => exists_outerU_small
    (rowParOf P (schedC b) CD A_pass (zero_le_one.trans (one_le_schedC b)) hCD hA0) hA0 hρ
  induction B with
  | zero =>
    obtain ⟨t₀, h0, h1⟩ := one 0
    refine ⟨t₀, h0, fun b hb hC => ?_⟩
    obtain rfl := Nat.le_zero.1 hb
    exact h1
  | succ B ih =>
    obtain ⟨t₃, h1, H1⟩ := ih
    obtain ⟨t₀, h0, H0⟩ := one (B + 1)
    refine ⟨min t₃ t₀, lt_min h1 h0, fun b hb hC t ht => ?_⟩
    rcases Nat.lt_or_ge B b with h2 | h2
    · obtain rfl : b = B + 1 := by omega
      exact H0 t (ht.trans (min_le_right _ _))
    · exact H1 b h2 hC t (ht.trans (min_le_left _ _))

/-- **Lags during a finished tile**: at most `33004 t ^ aStarPar`, by the entry bound of the rows, the
preconversion and the change during the tile. -/
theorem exists_lag_outer_at (P : ScaleParams) {A_pass : ℝ} (hA0 : 0 ≤ A_pass) {CD : ℝ} (hCD : 0 ≤ CD)
    {ρ₁ : ℝ} (hρ : ρ₁ < 1) (B : ℕ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ b ≤ B, ∀ (hC : 0 ≤ schedC b) (t : Clk), (t : ℝ) ≤ t₀ →
      ∀ {CH Cin : ℝ} (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin),
      RowSmall (rowParOf P (schedC b) CD A_pass hC hCD hA0) hCH hCin t →
      ∀ (R₁ : ℝ) (n NK : ℕ), (t : ℝ) ^ (-5 : ℝ) ≤ R₁ →
      (n : ℝ) ≤ (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t).N →
      (NK : ℝ) ≤ (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t).N →
      (rowR (rowParOf P (schedC b) CD A_pass hC hCD hA0) hCH hCin t).Λ +
          (rowR (rowParOf P (schedC b) CD A_pass hC hCD hA0) hCH hCin t).convErrU
            (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t) +
          outerU (farK (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t) A_pass hA0 ρ₁ hρ) t R₁ n NK ≤
        33004 * (t : ℝ) ^ Freedman.aStarPar := by
  obtain ⟨t₀, h₀, H₀⟩ := exists_outerU_caps_at P hA0 hCD hρ B
  refine ⟨t₀, h₀, fun b hb hC t ht CH Cin hCH hCin hS R₁ n NK hR₁ hn hNK => ?_⟩
  have hu := H₀ b hb hC t ht R₁ n NK hR₁ hn hNK
  have ht0 : (0 : ℝ) < t := t.2.1
  have h1 : (t : ℝ) ^ Freedman.sPar ≤ (t : ℝ) ^ Freedman.aStarPar :=
    Real.rpow_le_rpow_of_exponent_ge ht0 t.2.2 (by
      unfold Freedman.aStarPar Freedman.sPar; norm_num)
  have h2 : (t : ℝ) ^ (1 / 2 : ℝ) ≤ (t : ℝ) ^ Freedman.aStarPar :=
    Real.rpow_le_rpow_of_exponent_ge ht0 t.2.2 (by
      unfold Freedman.aStarPar Freedman.sPar; norm_num)
  have h3 := hS.lag
  have h4 := hS.convU
  linarith

/-- **The row bound of a finished tile is below the clock factor of the form errors.** The conclusion
bounds the right side of `tile_row_bound_outer` for the constants `rowK`, `rowR`. -/
theorem exists_rowRho_outer_at (P : ScaleParams) {A_pass : ℝ} (hA0 : 0 ≤ A_pass) {CD : ℝ} (hCD : 0 ≤ CD)
    {ρ₁ : ℝ} (hρ : ρ₁ < 1) {ε : ℝ} (hε : 0 < ε) (B : ℕ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ b ≤ B, ∀ (hC : 0 ≤ schedC b) (t : Clk), (t : ℝ) ≤ t₀ →
      ∀ {CH Cin : ℝ} (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin),
      RowSmall (rowParOf P (schedC b) CD A_pass hC hCD hA0) hCH hCin t →
      ∀ (R₀ R₁ : ℝ) (n NK : ℕ), (t : ℝ) ^ (-5 : ℝ) ≤ R₀ → (t : ℝ) ^ (-5 : ℝ) ≤ R₁ →
      (n : ℝ) ≤ (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t).N →
      (NK : ℝ) ≤ (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t).N →
      rowRho (farK (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t) A_pass hA0 ρ₁ hρ) t
        (outerU (farK (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t) A_pass hA0 ρ₁ hρ) t R₁ n NK)
        (((rowR (rowParOf P (schedC b) CD A_pass hC hCD hA0) hCH hCin t).Λ +
            (rowR (rowParOf P (schedC b) CD A_pass hC hCD hA0) hCH hCin t).convErrU
              (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t) +
            outerU (farK (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t) A_pass hA0 ρ₁ hρ) t R₁ n NK +
            (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t).C_ρ) / P.c_A)
        (P.C_r / P.c_A) P.C_r ((rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t).c / 96) R₀ n NK ≤
          ε * (t : ℝ) ^ (Freedman.aStarPar / 2) := by
  obtain ⟨t₁, h₁, H₁⟩ := exists_rowRho_caps_at P hA0 hCD hρ 3
    ((33000 + 1 + 3 + (P.C_r + P.C_r / P.c_A)) / P.c_A) hε B
  have hU := exists_outerU_caps_at P hA0 hCD hρ B
  obtain ⟨t₂, h₂, H₂⟩ := hU
  refine ⟨min t₁ t₂, lt_min h₁ h₂, ?_⟩
  intro b hb hC t ht CH Cin hCH hCin hS R₀ R₁ n NK hR₀ hR₁ hn hNK
  have ht0 : (0 : ℝ) < t := t.2.1
  have hu := H₂ b hb hC t (ht.trans (min_le_right _ _)) R₁ n NK hR₁ hn hNK
  have hx1 : (t : ℝ) ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht0.le t.2.2 (by
    unfold Freedman.aStarPar Freedman.sPar; norm_num)
  have hs1 : (t : ℝ) ^ Freedman.sPar ≤ 1 := Real.rpow_le_one ht0.le t.2.2 (by
    unfold Freedman.sPar; norm_num)
  have hh1 : (t : ℝ) ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht0.le t.2.2 (by norm_num)
  have hlag := hS.lag
  have hconv := hS.convU
  have hu0 : 0 ≤ outerU (farK (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t) A_pass hA0 ρ₁ hρ)
      t R₁ n NK := by
    have h1 := (farK (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t) A_pass hA0 ρ₁ hρ).cG_nn
    have h2 := (farK (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t) A_pass hA0 ρ₁ hρ).C_A_nn
    have h3 := Real.rpow_nonneg ht0.le Freedman.sPar
    unfold outerU; positivity
  have hΛ := (rowR (rowParOf P (schedC b) CD A_pass hC hCD hA0) hCH hCin t).Λ_nn
  have hE : 0 ≤ (rowR (rowParOf P (schedC b) CD A_pass hC hCD hA0) hCH hCin t).convErrU
      (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t) :=
    add_nonneg (mul_nonneg (RunConst.η_nn _) hΛ) (RunConst.eU_nn _ _)
  have hCρ := rhoC_nn P
  refine H₁ b hb hC t (ht.trans (min_le_left _ _)) _ _ R₀ n NK hu ?_ ?_ hR₀ hn hNK
  · refine div_nonneg ?_ P.hcA_pos.le
    have h4 : 0 ≤ (rowK (rowParOf P (schedC b) CD A_pass hC hCD hA0) t).C_ρ := hCρ
    linarith
  · refine (div_le_div_iff_of_pos_right P.hcA_pos).2 ?_
    change _ + _ + _ + (P.C_r + P.C_r / P.c_A) ≤ _
    linarith

/-! ## 5. The same with the clock chosen before `σ`

The clock depends on the numerical fields `fld P₀`, `C_met` and the value `CD` of the diagonal bound
(`rowCD P` in the applications, which depends on `fld P` only). -/

open Anderson3D.GapAUniform (fld Fld)

/-- The row constants depend on the numerical fields only. -/
lemma rowParOf_fld {P₀ P : ScaleParams} (hP : fld P = fld P₀) (hm : P.C_met = P₀.C_met)
    {CT Ap CD CD' : ℝ} (hCT : 0 ≤ CT) (hAp : 0 ≤ Ap) (hCD : 0 ≤ CD) (hCD' : 0 ≤ CD') (e : CD' = CD) :
    rowParOf P CT CD' Ap hCT hCD' hAp = rowParOf P₀ CT CD Ap hCT hCD hAp := by
  subst e
  have e1 : P.c_r = P₀.c_r := congrArg Fld.c_r hP
  have e2 : P.C_r = P₀.C_r := congrArg Fld.C_r hP
  have e3 : P.c_A = P₀.c_A := congrArg Fld.c_A hP
  have e4 : P.C_A = P₀.C_A := congrArg Fld.C_A hP
  unfold rowParOf
  simp only [e1, e2, e3, e4, hm]

lemma tileLagC_fld {P₀ P : ScaleParams} (hP : fld P = fld P₀) (hs : P.C_sp = P₀.C_sp) :
    tileLagC P = tileLagC P₀ ∧ tileDiagC P = tileDiagC P₀ := by
  have e2 : P.C_r = P₀.C_r := congrArg Fld.C_r hP
  have e3 : P.c_A = P₀.c_A := congrArg Fld.c_A hP
  unfold tileDiagC tileLagC cRows
  rw [e2, e3, hs]
  exact ⟨rfl, rfl⟩

/-- One clock for the row bound at all cascade caps up to `B`. -/
theorem exists_rowRho_caps (P₀ : ScaleParams) {A_pass : ℝ} (hA0 : 0 ≤ A_pass) {CD : ℝ} (hCD : 0 ≤ CD)
    {ρ₁ : ℝ} (hρ : ρ₁ < 1) (Cu G : ℝ) {ε : ℝ} (hε : 0 < ε) (B : ℕ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams), fld P = fld P₀ → P.C_met = P₀.C_met →
      ∀ (CD' : ℝ) (hCD' : 0 ≤ CD'), CD' = CD →
      ∀ b ≤ B, ∀ (hC : 0 ≤ schedC b) (t : Clk), (t : ℝ) ≤ t₀ →
      ∀ (u g R : ℝ) (kM NK : ℕ), u ≤ Cu * (t : ℝ) ^ Freedman.aStarPar → 0 ≤ g → g ≤ G →
      (t : ℝ) ^ (-5 : ℝ) ≤ R →
      (kM : ℝ) ≤ (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t).N →
      (NK : ℝ) ≤ (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t).N →
      rowRho (farK (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t) A_pass hA0 ρ₁ hρ) t u g
        (P.C_r / P.c_A) P.C_r (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t).ν R kM NK ≤
          ε * (t : ℝ) ^ (Freedman.aStarPar / 2) := by
  obtain ⟨t₀, h₀, H₀⟩ := exists_rowRho_caps_at P₀ hA0 hCD hρ Cu G hε B
  refine ⟨t₀, h₀, fun P hP hm CD' hCD' e b hb hC => ?_⟩
  have e2 : P.C_r = P₀.C_r := congrArg Fld.C_r hP
  have e3 : P.c_A = P₀.c_A := congrArg Fld.c_A hP
  simp only [rowParOf_fld hP hm hC hA0 hCD hCD' e, e2, e3]
  exact H₀ b hb hC

/-- `exists_outerU_small` with one clock for all cascade caps up to `B`. -/
theorem exists_outerU_caps (P₀ : ScaleParams) {A_pass : ℝ} (hA0 : 0 ≤ A_pass) {CD : ℝ} (hCD : 0 ≤ CD)
    {ρ₁ : ℝ} (hρ : ρ₁ < 1) (B : ℕ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams), fld P = fld P₀ → P.C_met = P₀.C_met →
      ∀ (CD' : ℝ) (hCD' : 0 ≤ CD'), CD' = CD →
      ∀ b ≤ B, ∀ (hC : 0 ≤ schedC b) (t : Clk), (t : ℝ) ≤ t₀ →
      ∀ (R : ℝ) (n NK : ℕ), (t : ℝ) ^ (-5 : ℝ) ≤ R →
      (n : ℝ) ≤ (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t).N →
      (NK : ℝ) ≤ (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t).N →
      outerU (farK (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t) A_pass hA0 ρ₁ hρ) t R n NK ≤
        3 * (t : ℝ) ^ Freedman.aStarPar := by
  obtain ⟨t₀, h₀, H₀⟩ := exists_outerU_caps_at P₀ hA0 hCD hρ B
  refine ⟨t₀, h₀, fun P hP hm CD' hCD' e b hb hC => ?_⟩
  simp only [rowParOf_fld hP hm hC hA0 hCD hCD' e]
  exact H₀ b hb hC

/-- **Lags during a finished tile**: at most `33004 t ^ aStarPar`, by the entry bound of the rows, the
preconversion and the change during the tile. -/
theorem exists_lag_outer (P₀ : ScaleParams) {A_pass : ℝ} (hA0 : 0 ≤ A_pass) {CD : ℝ} (hCD : 0 ≤ CD)
    {ρ₁ : ℝ} (hρ : ρ₁ < 1) (B : ℕ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams), fld P = fld P₀ → P.C_met = P₀.C_met →
      ∀ (CD' : ℝ) (hCD' : 0 ≤ CD'), CD' = CD →
      ∀ b ≤ B, ∀ (hC : 0 ≤ schedC b) (t : Clk), (t : ℝ) ≤ t₀ →
      ∀ {CH Cin : ℝ} (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin),
      RowSmall (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) hCH hCin t →
      ∀ (R₁ : ℝ) (n NK : ℕ), (t : ℝ) ^ (-5 : ℝ) ≤ R₁ →
      (n : ℝ) ≤ (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t).N →
      (NK : ℝ) ≤ (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t).N →
      (rowR (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) hCH hCin t).Λ +
          (rowR (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) hCH hCin t).convErrU
            (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t) +
          outerU (farK (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t) A_pass hA0 ρ₁ hρ) t R₁ n NK ≤
        33004 * (t : ℝ) ^ Freedman.aStarPar := by
  obtain ⟨t₀, h₀, H₀⟩ := exists_lag_outer_at P₀ hA0 hCD hρ B
  refine ⟨t₀, h₀, fun P hP hm CD' hCD' e b hb hC => ?_⟩
  simp only [rowParOf_fld hP hm hC hA0 hCD hCD' e]
  exact H₀ b hb hC

/-- **The row bound of a finished tile is below the clock factor of the form errors.** The conclusion
bounds the right side of `tile_row_bound_outer` for the constants `rowK`, `rowR`. -/
theorem exists_rowRho_outer (P₀ : ScaleParams) {A_pass : ℝ} (hA0 : 0 ≤ A_pass) {CD : ℝ} (hCD : 0 ≤ CD)
    {ρ₁ : ℝ} (hρ : ρ₁ < 1) {ε : ℝ} (hε : 0 < ε) (B : ℕ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams), fld P = fld P₀ → P.C_met = P₀.C_met →
      ∀ (CD' : ℝ) (hCD' : 0 ≤ CD'), CD' = CD →
      ∀ b ≤ B, ∀ (hC : 0 ≤ schedC b) (t : Clk), (t : ℝ) ≤ t₀ →
      ∀ {CH Cin : ℝ} (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin),
      RowSmall (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) hCH hCin t →
      ∀ (R₀ R₁ : ℝ) (n NK : ℕ), (t : ℝ) ^ (-5 : ℝ) ≤ R₀ → (t : ℝ) ^ (-5 : ℝ) ≤ R₁ →
      (n : ℝ) ≤ (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t).N →
      (NK : ℝ) ≤ (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t).N →
      rowRho (farK (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t) A_pass hA0 ρ₁ hρ) t
        (outerU (farK (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t) A_pass hA0 ρ₁ hρ) t R₁ n NK)
        (((rowR (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) hCH hCin t).Λ +
            (rowR (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) hCH hCin t).convErrU
              (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t) +
            outerU (farK (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t) A_pass hA0 ρ₁ hρ) t R₁ n NK +
            (rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t).C_ρ) / P.c_A)
        (P.C_r / P.c_A) P.C_r ((rowK (rowParOf P (schedC b) CD' A_pass hC hCD' hA0) t).c / 96) R₀ n NK ≤
          ε * (t : ℝ) ^ (Freedman.aStarPar / 2) := by
  obtain ⟨t₀, h₀, H₀⟩ := exists_rowRho_outer_at P₀ hA0 hCD hρ hε B
  refine ⟨t₀, h₀, fun P hP hm CD' hCD' e b hb hC => ?_⟩
  have e2 : P.C_r = P₀.C_r := congrArg Fld.C_r hP
  have e3 : P.c_A = P₀.c_A := congrArg Fld.c_A hP
  simp only [rowParOf_fld hP hm hC hA0 hCD hCD' e, e2, e3]
  exact H₀ b hb hC

/-- **The energy record of a scheduled tile at a good prefix**, from the entry facts of the trial and
the prestate condition at the good prefixes before. The clock is chosen before `σ`. The far part, the last
bracket, is a hypothesis. -/
theorem tile_rec_le_entry (P₀ : ScaleParams) (hsp₀ : 0 ≤ P₀.C_sp) {A_pass : ℝ} (hA0 : 0 ≤ A_pass)
    {CD : ℝ} (hCD : 0 ≤ CD) (C_pre : ℝ) (B : ℕ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams), fld P = fld P₀ → P.C_met = P₀.C_met → P.C_sp = P₀.C_sp →
      ∀ (CD' : ℝ) (hCD' : 0 ≤ CD'), CD' = CD → ∀ (H : HorizonConfig P) (I : SchedInp P H) (s : Fin H.m)
      (i : Fin (I.grid s).nT) (aux : Bool) (hC : 0 ≤ schedC I.B) (Rc : RunConst) (Rv η X : ℝ)
      (st1 : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool)
      (ω : TileOmega P H (I.cfg s i aux)) (k : ℕ) (A₀ : Finset (Torus3D H.L)),
      I.B ≤ B → H.clock s.val ≤ t₀ → H.clock s.val ≤ schedTstar I.B →
      TileEntry (I.cfg s i aux) (rowK (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) (clkOf H s.val))
        Rc A_pass Rv η X σ₀ st1 m →
      st1.activeSet ⊆ A₀ → k ≤ (I.cfg s i aux).numSlots →
      prefixGood (I.cfg s i aux) (fun j =>
        runTilePrefixK (I.cfg s i aux) (passSet (I.cfg s i aux) st1) st1 m σ₀ A_pass j ω) k →
      (∀ j < k, prefixGood (I.cfg s i aux) (fun j =>
          runTilePrefixK (I.cfg s i aux) (passSet (I.cfg s i aux) st1) st1 m σ₀ A_pass j ω) j →
        TilePrestateCondKS P H (I.cfg s i aux) (passSet (I.cfg s i aux) st1) A_pass C_pre
          (runTilePrefixK (I.cfg s i aux) (passSet (I.cfg s i aux) st1) st1 m σ₀ A_pass j ω)) →
      ∀ (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ) (z : ℕ → ℂ),
        |∑ j ∈ Finset.range k,
            globRec P A₀ (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₀ A_pass j ω))
              (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₀ A_pass (j + 1) ω)) f| ≤
          326 * H.clock s.val ^ (Freedman.aStarPar / 2) *
              splitE portSiteOf (H.clock 0 * H.clock s.val) (boxQ A₀ (I.cfg s i aux))
                (GapAJoin.boxRa I s i) f v +
            (|∑ j ∈ Finset.range k, stepFar (P := P) A₀ (I.cfg s i aux)
                (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₀ A_pass j ω))
                (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₀ A_pass (j + 1) ω)) f| +
              ∑ j ∈ Finset.range k, stepCross A₀ (I.cfg s i aux)
                (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₀ A_pass j ω))
                (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₀ A_pass (j + 1) ω)) f (z j)) := by
  have hρ : (0 : ℝ) < 1 := one_pos
  obtain ⟨t₁, h₁, H₁⟩ := exists_rowRho_caps P₀ hA0 hCD hρ (tileLagC P₀) (tileDiagC P₀) one_pos B
  obtain ⟨t₂, h₂, H₂⟩ := tile_rec_le_cfg P₀ A_pass C_pre B
  refine ⟨min t₁ t₂, lt_min h₁ h₂, ?_⟩
  intro P hP hm hs CD' hCD' eCD H I s i aux hC Rc Rv η X st1 m σ₀ ω k A₀ hIB ht htS hE hA hk hg hpre f v z
  have hsp : 0 ≤ P.C_sp := by rw [hs]; exact hsp₀
  obtain ⟨eL, eG⟩ := tileLagC_fld hP hs
  have hKQ : (I.cfg s i aux).K_0 ⊆ (I.cfg s i aux).Q_0 :=
    (I.K0_sub_test s i aux).trans (enl_mono _ (Nat.le_add_right _ _))
  have ht0 := H.clock_pos s.val
  have hR : ∀ x, x ∉ (I.cfg s i aux).Q_0 → ∀ y ∈ (I.cfg s i aux).K_0,
      H.clock s.val ^ (-5 : ℝ) ≤ dR x y := fun x hx y hy => by
    have h1 : (ResetGeom.torusLinfDist H.L x y : ℝ) ≤ dR x y := by
      unfold dR; exact_mod_cast SchedInp.l1_ge_linf x y
    refine le_trans ?_ ((I.notMem_Q0_linf s i aux hx (I.K0_sub_test s i aux hy)).trans h1)
    exact Real.rpow_le_rpow_of_exponent_ge ht0 (H.clock_le_one s.val) (by norm_num)
  have hcard : ((I.cfg s i aux).K_0.card : ℝ) ≤
      (rowK (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) (clkOf H s.val)).N :=
    (I.cfg s i aux).hK0_card
  have hkN : (k : ℝ) ≤ (rowK (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) (clkOf H s.val)).N := by
    refine le_trans (Nat.cast_le.2 (hk.trans ?_)) hcard
    have h1 := Finset.card_le_card (I.cfg s i aux).hslots_sub_K0
    rwa [List.toFinset_card_of_nodup (I.cfg s i aux).hslots_nodup] at h1
  have hsize := H₁ P hP hm CD' hCD' eCD I.B hIB hC (clkOf H s.val) (ht.trans (min_le_left _ _)) _ _ _ k
    (I.cfg s i aux).K_0.card (by rw [← eL]) (tileDiagC_nn P hsp) eG.le le_rfl hkN hcard
  have hrow := tile_row_good hE hA0 hsp rfl hρ hKQ hR hk hg.1
  have h3 := H₂ P hP H I s i aux _ st1 m σ₀ ω _ k k A₀ (1 * H.clock s.val ^ (Freedman.aStarPar / 2)) hIB
    (ht.trans (min_le_right _ _)) htS (trialCaps_good hE hA0 hsp hρ hk hg.1) hA le_rfl hg hpre
    (by have := Real.rpow_nonneg ht0.le (Freedman.aStarPar / 2); linarith)
    (fun j hj a ha hs => (hrow j hj a ha hs).trans hsize) f v z
  refine h3.trans (le_of_eq ?_)
  ring

end

end Anderson3D.GapALegalForm
