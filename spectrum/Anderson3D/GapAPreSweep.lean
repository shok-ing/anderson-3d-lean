import Anderson3D.GapAPreEntry
import Anderson3D.GapAExec2Sweep

/-!
# Part A, prestates: entry coordinates at every accumulator of the sweep

`entrySites_of_swInv`: at the accumulator before the `j`-th tile, the site invariant `SwInv` and the
coordinates at the start of the stage (`StageSites`, margin `4 η`) give `EntrySites` with margin
`2 η`. A site has been updated at most once, so the margin is lost at most once. Only the tiles
before `j` enter, through `SwInv`. `entrySites_retry`: the same after a rollback.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ}

/-- The sign rule picks the report closest to `a`. -/
lemma closest_sign (a M : ℝ) (hM : 0 ≤ M) (sg : Bool) :
    |a - Anderson3D.signVal (decide (0 < a)) * M| ≤ |a - Anderson3D.signVal sg * M| := by
  have hv : Anderson3D.signVal true = 1 := by simp [Anderson3D.signVal]
  have hv' : Anderson3D.signVal false = -1 := by simp [Anderson3D.signVal]
  rcases lt_or_ge 0 a with ha | ha
  · rw [decide_eq_true ha, hv]
    cases sg with
    | true => rw [hv]
    | false =>
      rw [hv', abs_of_nonneg (show 0 ≤ a - -1 * M by linarith), abs_le]
      constructor <;> linarith
  · rw [decide_eq_false (not_lt.mpr ha), hv']
    cases sg with
    | false => rw [hv']
    | true =>
      rw [hv, abs_of_nonpos (show a - 1 * M ≤ 0 by linarith), abs_le]
      constructor <;> linarith

/-- Replacing the sign by the one of the sign rule. -/
lemma siteOK_signRule {cr Cr cA CA C0 : ℝ} {sg : Bool} {sd : SiteData} {m : ℝ} (hs : s < H.m)
    (h : SiteOK P H s cr Cr cA CA C0 sg sd m) :
    SiteOK P H s cr Cr cA CA C0 (decide (0 < sd.a)) sd m := by
  have _ := hs
  have hM : 0 ≤ Replay.reportMag P.σ P.q H.m sd.clockIdx := Replay.reportMag_nonneg _ _ _ _
  have hcl := closest_sign sd.a _ hM sg
  refine ⟨h.r_lo, h.r_hi, h.A_lo, h.A_hi, h.ell_nn, h.mass_lo, h.mass_hi, h.cons, fun hk => ?_,
    h.clock, fun hk hp => hcl.trans (h.aux hk hp)⟩
  have h1 := h.rep hk
  unfold siteRep Replay.reportVal at h1 ⊢
  rw [← h1, sub_self, abs_zero] at hcl
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hcl)

/-- Changing the pending flag to `true`. -/
lemma siteOK_pend {cr Cr cA CA C0 C0' : ℝ} {sg : Bool} {sd : SiteData} {m : ℝ}
    (h : SiteOK P H s cr Cr cA CA C0 sg sd m) (p : Bool)
    (hp : sd.kind = .auxiliary → p = false →
      |sd.a - siteRep P H sg sd| ≤ C0' * Real.sqrt (H.clock s)) :
    SiteOK P H s cr Cr cA CA C0' sg (withP sd p) m :=
  ⟨h.r_lo, h.r_hi, h.A_lo, h.A_hi, h.ell_nn, h.mass_lo, h.mass_hi, h.cons, h.rep, h.clock,
    fun hk h' => hp hk h'⟩

/-- `siteOK_coupUpd` with a remaining margin `μ`. -/
theorem siteOK_coupUpd_margin (hs : s < H.m) {η μ C0 : ℝ} (hμ : 0 ≤ μ) (hsm : CoordSmall P H η)
    {sg : Bool} {sd : SiteData}
    (h : SiteOK P H s (P.c_r + μ + η) (P.C_r - μ - η) (P.c_A + μ + η) (P.C_A - μ - η) C0 sg sd 1)
    (hk : sd.kind = .coupled) (hck : sd.clockIdx = s) (f : Bool) :
    SiteOK P H s (P.c_r + μ) (P.C_r - μ) (P.c_A + μ) (P.C_A - μ) C0 (xor sg f)
      (coupUpd P H s sd sg f) P.q := by
  have hη := hsm.eta
  have h0 := siteOK_coupUpd hs hsm (h.mono (by linarith) (by linarith) (by linarith) (by linarith)
    le_rfl) hk hck f
  have hrC : ‖sd.rExact‖ ≤ P.C_r := h.r_hi.trans (by linarith)
  obtain ⟨hz, hr, hA⟩ := moebius_bounds hrC (abs_coupled_delta_le hs (h.rep hk) hck sg f) hsm.half
  obtain ⟨hAv, -⟩ := siteAv_coupUpd hs hk (h.cons hk) sg f hz
  set Δ := (coupledSlotUpdate P H s sd sg f).2.2.1 with hΔ
  have hr' : (coupUpd P H s sd sg f).rExact = sd.rExact / (1 - (Δ : ℂ) * sd.rExact) := rfl
  have hAd : ‖siteAv (H.clock s) (coupUpd P H s sd sg f) P.q - siteAv (H.clock s) sd 1‖ ≤ η := by
    rw [hAv, show siteAv (H.clock s) sd 1 / (1 - (Δ : ℂ) * sd.rExact) ^ 2 - siteAv (H.clock s) sd 1 =
      siteAv (H.clock s) sd 1 * (1 / (1 - (Δ : ℂ) * sd.rExact) ^ 2 - 1) by ring, norm_mul]
    calc ‖siteAv (H.clock s) sd 1‖ * ‖1 / (1 - (Δ : ℂ) * sd.rExact) ^ 2 - 1‖
        ≤ P.C_A * (20 * H.lam * P.C_r) :=
          mul_le_mul (h.A_hi.trans (by linarith)) hA (norm_nonneg _) (C_A_pos P).le
      _ ≤ η := by linarith [hsm.A]
  have htA := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hAd)
  have hrd := hr.trans hsm.r
  have htr := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hrd)
  refine ⟨?_, ?_, by linarith [h.A_lo], by linarith [h.A_hi], h0.ell_nn, h0.mass_lo, h0.mass_hi,
    h0.cons, h0.rep, h0.clock, h0.aux⟩
  · rw [hr']
    have him := (Complex.abs_im_le_norm (sd.rExact / (1 - (Δ : ℂ) * sd.rExact) - sd.rExact)).trans hrd
    rw [Complex.sub_im] at him
    linarith [(abs_le.mp him).1, h.r_lo]
  · rw [hr']; linarith [h.r_hi]

/-- **Coordinates at the start of a stage**, with margin `4 η`; every site has clock index `s`, and
auxiliary sites are pending. `R₀` bounds the stored values. -/
structure StageSites (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) (R₀ η : ℝ)
    (st0 : GlobalStageState H.L) : Prop where
  site : ∀ v, (st0.site v).kind ≠ .terminal →
    SiteOK P H s (P.c_r + 4 * η) (P.C_r - 4 * η) (P.c_A + 4 * η) (P.C_A - 4 * η) 0
      (decide (0 < (st0.site v).a)) (st0.site v) 1
  clock : ∀ v, (st0.site v).kind ≠ .terminal → (st0.site v).clockIdx = s
  stored : ∀ v, (st0.site v).kind = .coupled → ‖(st0.site v).rStored‖ ≤ R₀
  pend : ∀ v, (st0.site v).kind = .auxiliary → (st0.site v).pending = true

/-- Smallness for the sweep. -/
structure SweepRoomSmall (P : ScaleParams) (H : HorizonConfig P) (R₀ R : ℝ) : Prop where
  half : 4 * H.lam * R₀ ≤ 1
  step : 4 * H.lam * R₀ ^ 2 ≤ 1
  room : R₀ + 1 ≤ R

variable {Ω : Type}

/-- **Entry coordinates at every accumulator.** `T` is any configuration whose slots have not been
processed. -/
theorem entrySites_of_swInv {l : ℕ} (T : TileConfig P H s l) {R₀ R η : ℝ}
    (sch : SweepSchedule P H Ω s) {st0 : GlobalStageState H.L} {τ τ' hz : Torus3D H.L → Bool} {j : ℕ}
    {acc : SweepAccM H.L sch.nT} (hcs : CoordSmall P H η) (hconv : ConvSmall T R (2 * η))
    (hrm : SweepRoomSmall P H R₀ R) (h0 : StageSites P H s R₀ η st0)
    (hτ : ∀ v, (st0.site v).kind = .coupled → decide (0 < (st0.site v).a) = τ v)
    (hI : SwInv sch st0 τ τ' hz j acc) (hslot : ∀ v ∈ T.slotList, TodoAt sch j v)
    (σ₀ : Torus3D H.L → Bool) (hσ : ∀ v, σ₀ v = decide (0 < (acc.st.site v).a)) :
    EntrySites T R η (P.C_A + 2) σ₀ acc.st acc.mass := by
  have hη := hcs.eta
  have hs := T.hs_lt
  have hCA := C_A_pos P
  have hR0R : R₀ ≤ R := by linarith [hrm.room]
  refine ⟨fun v hv => ?_, fun v hvs hv => ?_, fun v hv => ?_⟩
  · rw [hσ v]
    have hS : SwSite P H s (st0.site v) (τ v) (τ' v) (hz v) (v ∈ acc.guards) (TodoAt sch j v)
      (acc.st.site v) (acc.mass v) := hI v
    revert hS hv
    generalize acc.st.site v = cur
    generalize acc.mass v = m
    intro hv hS
    cases hS with
    | old hk m => exact absurd hk hv
    | fresh hk ht p hp =>
      have h1 := (h0.site v hk).mono (cr' := P.c_r + 2 * η) (Cr' := P.C_r - 2 * η)
        (cA' := P.c_A + 2 * η) (CA' := P.C_A - 2 * η) (C0' := P.C_A + 2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
      exact siteOK_pend h1 p fun hx hp' => by
        rw [hp (h0.pend v hx)] at hp'; cases hp'
    | coup hk ht p hl =>
      have h1 := h0.site v (by rw [hk]; decide)
      rw [hτ v hk] at h1
      have h2 := siteOK_coupUpd_margin hs (μ := 2 * η) (by linarith) hcs
        (h1.mono (by linarith) (by linarith) (by linarith) (by linarith) le_rfl) hk
        (h0.clock v (by rw [hk]; decide)) (xor (τ v) (τ' v))
      have hkk : (coupUpd P H s (st0.site v) (τ v) (xor (τ v) (τ' v))).kind = .coupled := hk
      exact siteOK_signRule hs (siteOK_pend h2 p fun hx => by rw [hkk] at hx; cases hx)
    | aux hk ht ξ p hp =>
      have h1 := h0.site v hk
      have hck := h0.clock v hk
      by_cases hkc : (st0.site v).kind = .coupled
      · have h2 := siteOK_preconvert hs hconv (h1.mono (by linarith) (by linarith) (by linarith)
          (by linarith) le_rfl) le_rfl hkc ((h0.stored v hkc).trans hR0R)
        have hka : (preconvertSite (H.clock s) (st0.site v)).kind = .auxiliary := by
          unfold preconvertSite; rw [ite_eq_left hkc]
        have hck' : (preconvertSite (H.clock s) (st0.site v)).clockIdx = s := by
          unfold preconvertSite; rw [ite_eq_left hkc]; exact hck
        have h3 := siteOK_auxUpd hs (h2.mono le_rfl le_rfl le_rfl
          (show P.C_A - 2 * η ≤ P.C_A by linarith) le_rfl) hka hck' ξ
        have h4 : ‖siteAv (H.clock s) (auxUpd P (H.clock s) (preconvertSite (H.clock s) (st0.site v)) ξ)
            P.q‖ ≤ P.C_A - 2 * η := by
          have h5 := h2.A_hi
          have hne : (preconvertSite (H.clock s) (st0.site v)).kind ≠ .coupled := by rw [hka]; decide
          unfold siteAv at h5 ⊢
          rw [ite_eq_right hne] at h5
          rw [ite_eq_right (show (auxUpd P (H.clock s) (preconvertSite (H.clock s) (st0.site v)) ξ).kind ≠
            .coupled from hne)]
          exact h5
        have h6 : SiteOK P H s (P.c_r + 2 * η) (P.C_r - 2 * η) (P.c_A + 2 * η) (P.C_A - 2 * η)
            (P.C_A + 2) (decide (0 < (st0.site v).a))
            (auxUpd P (H.clock s) (preconvertSite (H.clock s) (st0.site v)) ξ) P.q :=
          ⟨h3.r_lo, h3.r_hi, h3.A_lo, h4, h3.ell_nn, h3.mass_lo, h3.mass_hi, h3.cons, h3.rep,
            h3.clock, fun hx hp' => (h3.aux hx hp').trans (le_of_eq (by ring))⟩
        refine siteOK_signRule hs (siteOK_pend h6 p fun hx _ => ?_)
        by_cases hpp : (st0.site v).pending = false
        · refine h6.aux hx ?_
          change (preconvertSite (H.clock s) (st0.site v)).pending = false
          rw [preconvertSite_pending]; exact hpp
        · have h7 : SiteOK P H s (P.c_r + 4 * η) (P.C_r - 4 * η) (P.c_A + 4 * η) (P.C_A - 4 * η) 0
              (decide (0 < (st0.site v).a)) (withP (st0.site v) false) 1 :=
            siteOK_pend h1 false fun hx' => by rw [hkc] at hx'; cases hx'
          have h8 := siteOK_preconvert hs hconv (h7.mono (by linarith) (by linarith) (by linarith)
            (by linarith) le_rfl) le_rfl hkc ((h0.stored v hkc).trans hR0R)
          have h9 := siteOK_auxUpd hs (h8.mono le_rfl le_rfl le_rfl
            (show P.C_A - 2 * η ≤ P.C_A by linarith) le_rfl)
            (by unfold preconvertSite; rw [ite_eq_left (show (withP (st0.site v) false).kind = .coupled
                  from hkc)])
            (by unfold preconvertSite; rw [ite_eq_left (show (withP (st0.site v) false).kind = .coupled
                  from hkc)]; exact hck) ξ
          rw [preconvertSite_withP] at h9
          have h10 := h9.aux hx rfl
          exact h10.trans (le_of_eq (by ring))
      · have hka : (st0.site v).kind = .auxiliary := by
          cases hx : (st0.site v).kind with
          | terminal => exact absurd hx hk
          | coupled => exact absurd hx hkc
          | auxiliary => rfl
        have hpt : p = true := hp.elim id fun h => absurd h.2 hkc
        rw [preconvertSite_of_ne _ _ hkc]
        have h2 := siteOK_auxUpd hs (h1.mono le_rfl le_rfl le_rfl
          (show P.C_A - 4 * η ≤ P.C_A by linarith) le_rfl) hka hck ξ
        have h4 : ‖siteAv (H.clock s) (auxUpd P (H.clock s) (st0.site v) ξ) P.q‖ ≤
            P.C_A - 4 * η := by
          have h5 := h1.A_hi
          unfold siteAv at h5 ⊢
          rw [ite_eq_right hkc] at h5
          rw [ite_eq_right (show (auxUpd P (H.clock s) (st0.site v) ξ).kind ≠ .coupled from hkc)]
          exact h5
        have h5 : SiteOK P H s (P.c_r + 2 * η) (P.C_r - 2 * η) (P.c_A + 2 * η) (P.C_A - 2 * η)
            (0 + P.C_A + 1) (decide (0 < (st0.site v).a)) (auxUpd P (H.clock s) (st0.site v) ξ) P.q :=
          ⟨by linarith [h2.r_lo], by linarith [h2.r_hi], by linarith [h2.A_lo], h4.trans (by linarith),
            h2.ell_nn, h2.mass_lo, h2.mass_hi, h2.cons, h2.rep, h2.clock, h2.aux⟩
        exact siteOK_signRule hs (siteOK_pend h5 p fun _ hp' => by rw [hpt] at hp'; cases hp')
    | term hk sd h1 h3 m => exact absurd h1 hv
  · obtain ⟨p, hp⟩ : ∃ p, acc.st.site v = withP (st0.site v) p ∧ acc.mass v = 1 := by
      have hS := hI v
      have ht := hslot v hvs
      revert hS hv
      generalize acc.st.site v = cur
      generalize acc.mass v = m
      intro hv hS
      cases hS with
      | old hk m => exact absurd hk hv
      | fresh hk ht p hp => exact ⟨p, rfl, rfl⟩
      | coup hk ht' p hl => exact absurd ht ht'
      | aux hk ht' ξ p hp => exact absurd ht ht'
      | term hk sd h1 h3 m => exact absurd h1 hv
    refine ⟨hp.2, ?_⟩
    rw [hp.1] at hv ⊢
    exact h0.clock v hv
  · have hS := hI v
    revert hS hv
    generalize acc.st.site v = cur
    generalize acc.mass v = m
    intro hv hS
    cases hS with
    | old hk m => rw [hk] at hv; cases hv
    | fresh hk ht p hp => exact (h0.stored v hv).trans hR0R
    | coup hk ht p hl =>
      have h1 := h0.site v (by rw [hk]; decide)
      have h2 := moebius_bounds (h0.stored v hk) (abs_coupled_delta_le hs (h1.rep hk)
        (h0.clock v (by rw [hk]; decide)) (τ v) (xor (τ v) (τ' v))) hrm.half
      have h3 := norm_sub_norm_le (coupUpd P H s (st0.site v) (τ v) (xor (τ v) (τ' v))).rStored
        (st0.site v).rStored
      have h4 : ‖(coupUpd P H s (st0.site v) (τ v) (xor (τ v) (τ' v))).rStored -
          (st0.site v).rStored‖ ≤ 1 := h2.2.1.trans hrm.step
      change ‖(coupUpd P H s (st0.site v) (τ v) (xor (τ v) (τ' v))).rStored‖ ≤ R
      linarith [h0.stored v hk, hrm.room]
    | aux hk ht ξ p hp =>
      have := auxUpd_kind (P := P) (t := H.clock s) (ξ := ξ) hk
      change (auxUpd P (H.clock s) (preconvertSite (H.clock s) (st0.site v)) ξ).kind = _ at hv
      rw [this] at hv; cases hv
    | term hk sd h1 h3 m => rw [h1] at hv; cases hv

/-- **Entry coordinates of the retry**: after the rollback, with the signs of the sign rule. The sign
rule reads only `a`, which the rollback does not change. -/
theorem entrySites_retry {l : ℕ} {T T' : TileConfig P H s l} {R η C0 : ℝ}
    {σ₀ σ₁ : Torus3D H.L → Bool} {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}
    (h : EntrySites T R η C0 σ₀ st0 mass0) (S : Finset (Torus3D H.L))
    (hσ₀ : ∀ v, σ₀ v = decide (0 < (st0.site v).a))
    (hσ₁ : ∀ v, σ₁ v = decide (0 < ((markPending st0 S).site v).a))
    (hslot : ∀ v ∈ T'.slotList, v ∈ T.slotList) :
    EntrySites T' R η C0 σ₁ (markPending st0 S) mass0 := by
  refine h.rollback S (fun v _ => ?_) hslot
  have ha : ((markPending st0 S).site v).a = (st0.site v).a := by
    unfold markPending; dsimp only; split_ifs <;> rfl
  rw [hσ₀, hσ₁, ha]

end

end Anderson3D.OrdinaryTile.GapAPre
