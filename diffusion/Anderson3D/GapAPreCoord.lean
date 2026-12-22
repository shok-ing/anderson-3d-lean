import Anderson3D.GapAExec2Tile
import Anderson3D.TileMatrixMoments

/-!
# Part A, prestates: coordinates of the active sites along a tile

`SiteOK cr Cr cA CA C0 sg sd m`: coordinate facts of one active site with data `sd`, port mass `m`
and saved sign `sg`. At tile entry they are assumed with a margin `η` (`Cr - η` etc.); a site is
updated at most once in a sweep, and one update moves `r` and `A` by `O(λ)`, so they hold with the
constants of `P` at every later prefix (`siteOK_of_stInv`). No reply is assumed to be the true sign.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix ComplexOrder
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Normalization factor of a site with port mass `m` at clock `t`. -/
def siteAv (t : ℝ) (sd : SiteData) (m : ℝ) : ℂ :=
  if sd.kind = .coupled then Replay.A_coupled sd.a (m * t) sd.rExact else (sd.ℓ : ℂ)

/-- Report carried by the clock index of a site with sign `sg`. -/
def siteRep (P : ScaleParams) (H : HorizonConfig P) (sg : Bool) (sd : SiteData) : ℝ :=
  Replay.reportVal P.σ P.q H.m sd.clockIdx (Anderson3D.signVal sg)

/-- Coordinate facts of one active site. -/
structure SiteOK (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) (cr Cr cA CA C0 : ℝ)
    (sg : Bool) (sd : SiteData) (m : ℝ) : Prop where
  r_lo : cr ≤ sd.rExact.im
  r_hi : ‖sd.rExact‖ ≤ Cr
  A_lo : cA ≤ ‖siteAv (H.clock s) sd m‖
  A_hi : ‖siteAv (H.clock s) sd m‖ ≤ CA
  ell_nn : sd.kind = .auxiliary → 0 ≤ sd.ℓ
  mass_lo : P.q ≤ m
  mass_hi : m ≤ 1
  cons : sd.kind = .coupled → sd.a ^ 2 + m * H.clock s = Replay.lambdaSq P.σ P.q H.m
  rep : sd.kind = .coupled → sd.a = siteRep P H sg sd
  clock : sd.clockIdx = s ∨ sd.clockIdx = s + 1
  aux : sd.kind = .auxiliary → sd.pending = false →
    |sd.a - siteRep P H sg sd| ≤ C0 * Real.sqrt (H.clock s)

/-- Weakening of the constants. -/
lemma SiteOK.mono {cr Cr cA CA C0 cr' Cr' cA' CA' C0' : ℝ} {sg : Bool} {sd : SiteData} {m : ℝ}
    (h : SiteOK P H s cr Cr cA CA C0 sg sd m) (h1 : cr' ≤ cr) (h2 : Cr ≤ Cr') (h3 : cA' ≤ cA)
    (h4 : CA ≤ CA') (h5 : C0 ≤ C0') : SiteOK P H s cr' Cr' cA' CA' C0' sg sd m where
  r_lo := h1.trans h.r_lo
  r_hi := h.r_hi.trans h2
  A_lo := h3.trans h.A_lo
  A_hi := h.A_hi.trans h4
  ell_nn := h.ell_nn
  mass_lo := h.mass_lo
  mass_hi := h.mass_hi
  cons := h.cons
  rep := h.rep
  clock := h.clock
  aux := fun hk hp => (h.aux hk hp).trans (mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _))

/-- On an auxiliary site the scale is the normalization factor. -/
lemma SiteOK.ell_bounds {cr Cr cA CA C0 : ℝ} {sg : Bool} {sd : SiteData} {m : ℝ}
    (h : SiteOK P H s cr Cr cA CA C0 sg sd m) (hk : sd.kind = .auxiliary) :
    cA ≤ sd.ℓ ∧ sd.ℓ ≤ CA := by
  have hA : siteAv (H.clock s) sd m = (sd.ℓ : ℂ) := by
    unfold siteAv; rw [ite_eq_right (by rw [hk]; decide)]
  have h1 := h.A_lo; have h2 := h.A_hi
  rw [hA, Complex.norm_of_nonneg (h.ell_nn hk)] at h1 h2
  exact ⟨h1, h2⟩

/-! ## Reports -/

lemma signVal_sq (b : Bool) : (Anderson3D.signVal b) ^ 2 = 1 := by
  cases b <;> simp [Anderson3D.signVal]

lemma abs_signVal (b : Bool) : |Anderson3D.signVal b| = 1 := by
  cases b <;> simp [Anderson3D.signVal]

lemma lam_nonneg (H : HorizonConfig P) : 0 ≤ H.lam := Real.sqrt_nonneg _

lemma clock_succ (H : HorizonConfig P) (s : ℕ) : H.clock (s + 1) = P.q * H.clock s := by
  unfold HorizonConfig.clock Replay.clockM; rw [pow_succ]; ring

/-- A report has size at most `λ`. -/
lemma abs_reportVal_le (H : HorizonConfig P) (hs : s < H.m) {k : ℕ} (hk : k ≤ H.m) (b : Bool) :
    |Replay.reportVal P.σ P.q H.m k (Anderson3D.signVal b)| ≤ H.lam := by
  unfold Replay.reportVal
  rw [abs_mul, abs_signVal, one_mul, abs_of_nonneg (Replay.reportMag_nonneg _ _ _ _)]
  have h := sigma_sub_reportMag_le H hs
  exact (h.2.2.1 k hk).1.trans h.1

/-- The increment of a coupled update has size at most `2λ`, whatever the reply. -/
lemma abs_coupled_delta_le (hs : s < H.m) {sd : SiteData} {sg : Bool}
    (hrep : sd.a = siteRep P H sg sd) (hck : sd.clockIdx = s) (b f : Bool) :
    |(coupledSlotUpdate P H s sd b f).2.2.1| ≤ 2 * H.lam := by
  change |Anderson3D.signVal (xor b f) * Replay.reportMag P.σ P.q H.m (s + 1) - sd.a| ≤ _
  have h1 := abs_reportVal_le H hs (Nat.succ_le_of_lt hs) (xor b f)
  have h2 := abs_reportVal_le H hs hs.le sg
  unfold siteRep at hrep
  rw [hck] at hrep
  rw [hrep]
  unfold Replay.reportVal at h1 h2 ⊢
  have := abs_sub (Anderson3D.signVal (xor b f) * Replay.reportMag P.σ P.q H.m (s + 1))
    (Anderson3D.signVal sg * Replay.reportMag P.σ P.q H.m s)
  linarith

/-! ## One coupled update -/

/-- Elementary bounds of the Möbius update `r ↦ r / (1 - Δ r)`. -/
lemma moebius_bounds {r : ℂ} {Δ Cr lam : ℝ} (hr : ‖r‖ ≤ Cr) (hΔ : |Δ| ≤ 2 * lam)
    (hsm : 4 * lam * Cr ≤ 1) :
    1 - (Δ : ℂ) * r ≠ 0 ∧ ‖r / (1 - (Δ : ℂ) * r) - r‖ ≤ 4 * lam * Cr ^ 2 ∧
    ‖1 / (1 - (Δ : ℂ) * r) ^ 2 - 1‖ ≤ 20 * lam * Cr := by
  have hCr : 0 ≤ Cr := (norm_nonneg r).trans hr
  have hlam : 0 ≤ lam := by have := (abs_nonneg Δ).trans hΔ; linarith
  have hδ : ‖(Δ : ℂ) * r‖ ≤ 2 * lam * Cr := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hΔ hr (norm_nonneg _) (by linarith)
  have hδ2 : ‖(Δ : ℂ) * r‖ ≤ 1 / 2 := hδ.trans (by linarith)
  have hz : 1 / 2 ≤ ‖1 - (Δ : ℂ) * r‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((Δ : ℂ) * r)
    rw [norm_one] at this; linarith
  have hz0 : 1 - (Δ : ℂ) * r ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
  have hzinv : ‖1 - (Δ : ℂ) * r‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  refine ⟨hz0, ?_, ?_⟩
  · have he : r / (1 - (Δ : ℂ) * r) - r = r * ((Δ : ℂ) * r) * (1 - (Δ : ℂ) * r)⁻¹ := by
      rw [div_eq_mul_inv]; linear_combination r * mul_inv_cancel₀ hz0
    rw [he, norm_mul, norm_mul r, norm_inv]
    calc ‖r‖ * ‖(Δ : ℂ) * r‖ * ‖1 - (Δ : ℂ) * r‖⁻¹ ≤ Cr * (2 * lam * Cr) * 2 := by
          refine mul_le_mul (mul_le_mul hr hδ (norm_nonneg _) hCr) hzinv
            (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      _ = 4 * lam * Cr ^ 2 := by ring
  · have he : 1 / (1 - (Δ : ℂ) * r) ^ 2 - 1 =
        ((Δ : ℂ) * r) * (2 - (Δ : ℂ) * r) * ((1 - (Δ : ℂ) * r)⁻¹ * (1 - (Δ : ℂ) * r)⁻¹) := by
      field_simp; ring
    have h2 : ‖2 - (Δ : ℂ) * r‖ ≤ 5 / 2 := by
      have := norm_sub_le (2 : ℂ) ((Δ : ℂ) * r)
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num] at this; linarith
    rw [he, norm_mul, norm_mul ((Δ : ℂ) * r), norm_mul (1 - (Δ : ℂ) * r)⁻¹, norm_inv]
    calc ‖(Δ : ℂ) * r‖ * ‖2 - (Δ : ℂ) * r‖ * (‖1 - (Δ : ℂ) * r‖⁻¹ * ‖1 - (Δ : ℂ) * r‖⁻¹)
        ≤ (2 * lam * Cr) * (5 / 2) * (2 * 2) := by
          refine mul_le_mul (mul_le_mul hδ h2 (norm_nonneg _) (by positivity))
            (mul_le_mul hzinv hzinv (inv_nonneg.mpr (norm_nonneg _)) (by norm_num)) ?_
            (by positivity)
          exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _))
      _ = 20 * lam * Cr := by ring

/-- The normalization factor after a coupled update. -/
lemma siteAv_coupUpd (hs : s < H.m) {sd : SiteData} (hk : sd.kind = .coupled)
    (hcons : sd.a ^ 2 + 1 * H.clock s = Replay.lambdaSq P.σ P.q H.m) (b f : Bool)
    (h1 : 1 - ((coupledSlotUpdate P H s sd b f).2.2.1 : ℂ) * sd.rExact ≠ 0) :
    siteAv (H.clock s) (coupUpd P H s sd b f) P.q =
      siteAv (H.clock s) sd 1 / (1 - ((coupledSlotUpdate P H s sd b f).2.2.1 : ℂ) * sd.rExact) ^ 2 ∧
    (coupUpd P H s sd b f).a ^ 2 + P.q * H.clock s = Replay.lambdaSq P.σ P.q H.m := by
  have _ := hs
  set Δ := (coupledSlotUpdate P H s sd b f).2.2.1 with hΔ
  have ha_eq : sd.a + Δ = Anderson3D.signVal (xor b f) * Replay.reportMag P.σ P.q H.m (s + 1) := by
    rw [hΔ]; dsimp only [coupledSlotUpdate]; ring
  have hclock : P.q * H.clock s = Replay.clockM P.σ P.q H.m (s + 1) := (clock_succ H s).symm
  have ha' : (sd.a + Δ) ^ 2 + P.q * H.clock s = Replay.lambdaSq P.σ P.q H.m := by
    rw [ha_eq, hclock]
    exact Replay.reportVal_sq_add_clockM P.hq0 P.hq_lt1 H.hm_pos (s + 1) (signVal_sq _)
  have hsc := TrialUpdates.coupled_slot_scalar_identities sd.a (H.clock s) P.w P.q H.lam Δ
    sd.rExact 0 (by unfold ScaleParams.w; ring) (by rw [H.lam_sq]; linarith) (by rwa [H.lam_sq]) h1
  have hk' : (coupUpd P H s sd b f).kind = .coupled := hk
  have hd : (coupUpd P H s sd b f).a = sd.a + Δ := by rw [ha_eq]; rfl
  refine ⟨?_, by rw [hd]; exact ha'⟩
  unfold siteAv
  rw [ite_eq_left hk', ite_eq_left hk, hd, one_mul]
  exact hsc.1

/-- Smallness needed for one update, for margin `η`. -/
structure CoordSmall (P : ScaleParams) (H : HorizonConfig P) (η : ℝ) : Prop where
  eta : 0 ≤ η
  half : 4 * H.lam * P.C_r ≤ 1
  r : 4 * H.lam * P.C_r ^ 2 ≤ η
  A : 20 * H.lam * P.C_r * P.C_A ≤ η

lemma C_r_pos (P : ScaleParams) : 0 < P.C_r := P.hcr_pos.trans_le P.hcr_le
lemma C_A_pos (P : ScaleParams) : 0 < P.C_A := P.hcA_pos.trans_le P.hcA_le

/-- **A coupled update keeps the coordinate facts** (reply `f` arbitrary). -/
theorem siteOK_coupUpd (hs : s < H.m) {η C0 : ℝ} (hsm : CoordSmall P H η) {sg : Bool}
    {sd : SiteData} (h : SiteOK P H s (P.c_r + η) (P.C_r - η) (P.c_A + η) (P.C_A - η) C0 sg sd 1)
    (hk : sd.kind = .coupled) (hck : sd.clockIdx = s) (f : Bool) :
    SiteOK P H s P.c_r P.C_r P.c_A P.C_A C0 (xor sg f) (coupUpd P H s sd sg f) P.q := by
  have hrC : ‖sd.rExact‖ ≤ P.C_r := h.r_hi.trans (by linarith [hsm.eta])
  obtain ⟨hz, hr, hA⟩ := moebius_bounds hrC (abs_coupled_delta_le hs (h.rep hk) hck sg f) hsm.half
  obtain ⟨hAv, hcons⟩ := siteAv_coupUpd hs hk (h.cons hk) sg f hz
  set Δ := (coupledSlotUpdate P H s sd sg f).2.2.1 with hΔ
  have hr' : (coupUpd P H s sd sg f).rExact = sd.rExact / (1 - (Δ : ℂ) * sd.rExact) := rfl
  have hk' : (coupUpd P H s sd sg f).kind = .coupled := hk
  have hAd : ‖siteAv (H.clock s) (coupUpd P H s sd sg f) P.q - siteAv (H.clock s) sd 1‖ ≤ η := by
    rw [hAv, show siteAv (H.clock s) sd 1 / (1 - (Δ : ℂ) * sd.rExact) ^ 2 - siteAv (H.clock s) sd 1 =
      siteAv (H.clock s) sd 1 * (1 / (1 - (Δ : ℂ) * sd.rExact) ^ 2 - 1) by ring, norm_mul]
    calc ‖siteAv (H.clock s) sd 1‖ * ‖1 / (1 - (Δ : ℂ) * sd.rExact) ^ 2 - 1‖
        ≤ P.C_A * (20 * H.lam * P.C_r) :=
          mul_le_mul (h.A_hi.trans (by linarith [hsm.eta])) hA (norm_nonneg _) (C_A_pos P).le
      _ ≤ η := by linarith [hsm.A]
  have htA := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hAd)
  have htr := (abs_norm_sub_norm_le _ _).trans (hr.trans hsm.r)
  have htr' := abs_le.mp htr
  refine ⟨?_, ?_, by linarith [h.A_lo], by linarith [h.A_hi], ?_, le_rfl, P.hq_lt1.le,
    fun _ => hcons, fun _ => rfl, Or.inr rfl, ?_⟩
  · rw [hr']
    have him := (Complex.abs_im_le_norm (sd.rExact / (1 - (Δ : ℂ) * sd.rExact) - sd.rExact)).trans
      (hr.trans hsm.r)
    rw [Complex.sub_im] at him
    linarith [(abs_le.mp him).1, h.r_lo]
  · rw [hr']; linarith [h.r_hi]
  · rw [hk']; exact fun h' => by cases h'
  · rw [hk']; exact fun h' => by cases h'

/-- **An auxiliary update keeps the coordinate facts** (reply `ξ` arbitrary). -/
theorem siteOK_auxUpd (hs : s < H.m) {cr Cr cA C0 : ℝ} {sg : Bool} {sd : SiteData}
    (h : SiteOK P H s cr Cr cA P.C_A C0 sg sd 1) (hk : sd.kind = .auxiliary)
    (hck : sd.clockIdx = s) (ξ : Bool) :
    SiteOK P H s cr Cr cA P.C_A (C0 + P.C_A + 1) sg (auxUpd P (H.clock s) sd ξ) P.q := by
  have hk' : (auxUpd P (H.clock s) sd ξ).kind = .auxiliary := hk
  have hne : sd.kind ≠ .coupled := by rw [hk]; decide
  have hAv : siteAv (H.clock s) (auxUpd P (H.clock s) sd ξ) P.q = siteAv (H.clock s) sd 1 := by
    unfold siteAv; rw [ite_eq_right hne, ite_eq_right (by rw [hk']; decide)]; rfl
  have hell := h.ell_bounds hk
  have hwt : Real.sqrt (P.w * H.clock s) ≤ Real.sqrt (H.clock s) := by
    refine Real.sqrt_le_sqrt ?_
    have hw1 : P.w ≤ 1 := by unfold ScaleParams.w; linarith [P.hq0]
    nlinarith [H.clock_pos s]
  refine ⟨h.r_lo, h.r_hi, by rw [hAv]; exact h.A_lo, by rw [hAv]; exact h.A_hi, fun _ => h.ell_nn hk,
    le_rfl, P.hq_lt1.le, ?_, ?_, Or.inr (congrArg (· + 1) hck), fun _ hp => ?_⟩
  · rw [hk']; exact fun h' => by cases h'
  · rw [hk']; exact fun h' => by cases h'
  · have h0 := h.aux hk hp
    have hrs : |siteRep P H sg (auxUpd P (H.clock s) sd ξ) - siteRep P H sg sd| ≤
        Real.sqrt (H.clock s) := by
      have hidx : (auxUpd P (H.clock s) sd ξ).clockIdx = s + 1 := congrArg (· + 1) hck
      unfold siteRep Replay.reportVal
      rw [hidx, hck, ← mul_sub, abs_mul, abs_signVal, one_mul]
      have h3 := (sigma_sub_reportMag_le H hs).2.2.2
      rw [abs_of_nonneg h3.1]; exact h3.2.trans hwt
    have hmv : |(auxUpd P (H.clock s) sd ξ).a - sd.a| ≤ P.C_A * Real.sqrt (H.clock s) := by
      have he : (auxUpd P (H.clock s) sd ξ).a - sd.a =
          Anderson3D.signVal ξ * sd.ℓ * Real.sqrt (P.w * H.clock s) := by
        change sd.a + Anderson3D.signVal ξ * sd.ℓ * Real.sqrt (P.w * H.clock s) - sd.a = _; ring
      rw [he, abs_mul, abs_mul, abs_signVal, one_mul, abs_of_nonneg (h.ell_nn hk),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul hell.2 hwt (Real.sqrt_nonneg _) (C_A_pos P).le
    have h1 := abs_le.mp h0; have h2 := abs_le.mp hrs; have h3 := abs_le.mp hmv
    rw [abs_le]; constructor <;> nlinarith

/-! ## All active sites of a prefix -/

/-- **Entry facts of a tile**: coordinates with margin `η` at every active site (after the
preconversion), and mass `1`, clock index `s` at the active slots. -/
structure EntryCoord (T : TileConfig P H s l) (η C0 : ℝ) (σ₀ : Torus3D H.L → Bool)
    (pre : Torus3D H.L → SiteData) (m0 : Torus3D H.L → ℝ) : Prop where
  site : ∀ v, (pre v).kind ≠ .terminal →
    SiteOK P H s (P.c_r + η) (P.C_r - η) (P.c_A + η) (P.C_A - η) C0 (σ₀ v) (pre v) (m0 v)
  slot : ∀ v ∈ T.slotList, (pre v).kind ≠ .terminal → m0 v = 1 ∧ (pre v).clockIdx = s

/-- **Coordinate facts at every prefix without alarm**, for every active site, with the constants
of `P`. -/
theorem siteOK_of_stInv {T : TileConfig P H s l} {η C0 : ℝ} {σ₀ : Torus3D H.L → Bool}
    {ω : TileOmega P H T} {pre : Torus3D H.L → SiteData} {m0 : Torus3D H.L → ℝ}
    {st : TileExecState P H T} (hsm : CoordSmall P H η) (hent : EntryCoord T η C0 σ₀ pre m0)
    (h : StInv T σ₀ ω pre m0 st) (v : Torus3D H.L) (hv : (st.curSt.site v).kind ≠ .terminal) :
    SiteOK P H s P.c_r P.C_r P.c_A P.C_A (C0 + P.C_A + 1) (st.savedSign v) (st.curSt.site v)
      (st.portMass v) := by
  obtain ⟨hI, _⟩ := h
  have hη := hsm.eta
  have hCA := (C_A_pos P).le
  have hpn := (hI.site v).pre_nonterm hv
  have h0 := hent.site v hpn
  have hS := hI.site v
  have hcoup := hI.sign_coup v
  revert hS hcoup hv
  generalize st.curSt.site v = cur
  generalize st.portMass v = pm
  intro hv hS hcoup
  cases hS with
  | keep hkeep =>
    have hsv : st.savedSign v = σ₀ v := by
      by_cases hvs : v ∈ T.slotList
      · rcases hkeep hvs with h' | h'
        · exact hI.sign_rem v h'
        · exact absurd h' hpn
      · exact hI.sign_other v (Or.inl hvs)
    rw [hsv]
    exact h0.mono (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  | coup hs hr hk hrev =>
    obtain ⟨hm, hck⟩ := hent.slot v hs hpn
    rw [hcoup hs hr hk]
    rw [hm] at h0
    exact (siteOK_coupUpd T.hs_lt hsm h0 hk hck _).mono le_rfl le_rfl le_rfl le_rfl (by linarith)
  | aux hs hr hk ξ =>
    obtain ⟨hm, hck⟩ := hent.slot v hs hpn
    rw [hI.sign_other v (Or.inr (by rw [hk]; decide))]
    rw [hm] at h0
    exact siteOK_auxUpd T.hs_lt (h0.mono (by linarith) (by linarith) (by linarith) (by linarith)
      le_rfl) hk hck ξ
  | term x hx hrev hd hk hp sd h1 h2 h3 => exact absurd h1 hv

/-- A remaining active slot still has its entry data, mass `1` and clock index `s`. -/
theorem rem_untouched {T : TileConfig P H s l} {η C0 : ℝ} {σ₀ : Torus3D H.L → Bool}
    {ω : TileOmega P H T} {pre : Torus3D H.L → SiteData} {m0 : Torus3D H.L → ℝ}
    {st : TileExecState P H T} (hent : EntryCoord T η C0 σ₀ pre m0) (h : StInv T σ₀ ω pre m0 st)
    {v : Torus3D H.L} (hr : v ∈ st.remSlots) (hv : (st.curSt.site v).kind ≠ .terminal) :
    st.curSt.site v = pre v ∧ st.portMass v = 1 ∧ (st.curSt.site v).clockIdx = s := by
  obtain ⟨h1, h2⟩ := (h.1.site v).untouched hr hv
  have h3 := hent.slot v (h.1.rem_sub v hr) (h1 ▸ hv)
  exact ⟨h1, h2.trans h3.1, by rw [h1]; exact h3.2⟩

end

end Anderson3D.OrdinaryTile.GapAPre
