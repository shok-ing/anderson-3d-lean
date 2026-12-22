import Anderson3D.GapAReset2Lag
import Anderson3D.GapAExec2
import Anderson3D.MasterRepair3Room

/-!
# The first reset, complete: legality data and mid-stage room, for the mass-aware execution

* `SweepLag`: the two lag bounds of the row sweep at the sweep end.
* `SweepRoom`: the three rooms at the sweep end.
* `first_reset_complete`: from a `PreResetCore` with the prescribed `θ₁, ψ₁, M_diag`, the lag bounds
  and the rooms, the bundle `PreResetAnalytic` for the chosen root and any stored vector within
  `t^5000`, and `MidRoom` after the reset.
* `execM_first_reset`: the same for `ExecDataM`, with the stage-dependent radius
  `1/(K log(2/H.clock (s+1)))`; it concludes the `hAn` clause of `GapALegal.legal_reset_family` and
  the clause `midRoom` of the mid-stage predicate.

All constants are fixed before the scale parameters, the horizon, the data, the energy and the state.
-/

namespace Anderson3D.GapAReset2

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.GapA.Exec Anderson3D.FullAssemblyRepaired3
open AndersonTools
open scoped Matrix

noncomputable section

/-- Size of the lag at the sweep end in `B₊`, in the entering clock: the bound of
`RowSweep.Ends.bPlus_pow` for the sup bound `Λ t_s^lagExp` of `RowSweep.Ends.lag_pow`. -/
def lagBPlus {P : ScaleParams} (H : HorizonConfig P) (s : ℕ) (Λ C_ρ : ℝ) : ℝ :=
  H.clock s ^ bPlusExp P + Real.sqrt (H.clock s) *
    ((Λ * H.clock s ^ lagExp + C_ρ + 1) * (Λ * H.clock s ^ lagExp))

/-- The two lag bounds at the sweep end, as proved for the row sweep. -/
structure SweepLag {P : ScaleParams} (H : HorizonConfig P) (s : ℕ) (st : GlobalStageState H.L)
    (Λ C_ρ Λ₀ C_ρ₀ : ℝ) : Prop where
  Λ_nn : 0 ≤ Λ
  Λ_le : Λ ≤ Λ₀
  Cρ_nn : 0 ≤ C_ρ
  Cρ_le : C_ρ ≤ C_ρ₀
  sup : ∀ i ∈ st.activeSet, ‖st.siteU i‖ ≤ Λ * H.clock s ^ lagExp
  bPlus : ResetGeom.ResetParams.weightedBPlus st.activeF st.t
    (fun i : {x // x ∈ st.activeSet} => st.siteU i.1) ≤ lagBPlus H s Λ C_ρ

/-- The three rooms at the sweep end. -/
structure SweepRoom {P : ScaleParams} (H : HorizonConfig P) (s : ℕ) (st : GlobalStageState H.L)
    (κ_sw ρ_sw C₁ D C_s : ℝ) : Prop where
  D_nn : 0 ≤ D
  Cs_nn : 0 ≤ C_s
  D_le : D ≤ 1 + P.q * H.clock s ^ Freedman.kPar + C₁ * H.clock s ^ (Freedman.aStarPar / 2)
  room : MidRoom κ_sw ρ_sw D C_s st

/-- **The first reset, complete.** `M₀` is any factor needed in front of `θ₁`. -/
theorem first_reset_complete
    (c_r c_A M_G C_A M_aux C_r ρ C_met c_ell Λ₀ C_ρ₀ M₀ κ_sw κ_mid ρ_sw ρ_mid C₁ C₁' : ℝ)
    (hcr : 0 < c_r) (hcA : 0 < c_A) (hMG : 0 ≤ M_G) (hCA : 0 ≤ C_A) (hMa : 0 ≤ M_aux) (hCr : 0 ≤ C_r)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hcell : 0 < c_ell) (hΛ₀ : 0 ≤ Λ₀) (hCρ₀ : 0 ≤ C_ρ₀) (hM₀ : 0 ≤ M₀)
    (hκ0 : 0 ≤ κ_sw) (hκ : κ_sw < κ_mid) (hρm : ρ_sw < ρ_mid) (hC₁ : 0 ≤ C₁) (hC₁' : C₁ < C₁') :
    ∃ C₀ K C_b C_D : ℝ, 1 ≤ C₀ ∧ 0 < K ∧ 1 ≤ C_b ∧ 0 ≤ C_D ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) (st : GlobalStageState H.L)
        (C : PreResetCore P H s st), c_r ≤ P.c_r → c_A ≤ P.c_A → P.C_A ≤ C_A → P.M_aux ≤ M_aux →
        P.C_r ≤ C_r → P.ρ_shift ≤ ρ → P.C_met ≤ C_met → C.M_G ≤ M_G → c_ell ≤ P.c_ell →
        (∀ i ∈ st.activeSet, P.c_ell ≤ (st.site i).ℓ) →
        (∀ i ∈ st.activeSet, |(st.site i).a| ≤ P.M_aux) →
        ∀ Λ C_ρ D C_s : ℝ, SweepLag H s st Λ C_ρ Λ₀ C_ρ₀ → SweepRoom H s st κ_sw ρ_sw C₁ D C_s →
        C.θ₁ = 2 * resetCinv C₀ st.t * (Λ * H.clock s ^ lagExp) →
        C.ψ₁ = 2 * resetCinv C₀ st.t * lagBPlus H s Λ C_ρ →
        C.M_diag = C_D * C.θ₁ →
        C_b * rootEps st.t ≤ 1 →
        ∀ c_κ₀ C_κ₀ : ℝ,
        (∀ i ∈ st.activeSet, (st.site i).kind = .coupled →
          let κ := ((st.site i).a : ℂ) + ((st.site i).rExact)⁻¹
          c_κ₀ ≤ -κ.im ∧ -κ.im ≤ C_κ₀ ∧ ‖κ‖ ≤ C_κ₀) →
        P.c_κ ≤ c_κ₀ - C_b * rootEps st.t → C_κ₀ + C_b * rootEps st.t ≤ P.C_κ →
        ∀ rStored₁ : {i // i ∈ st.activeSet} → ℂ,
        (∀ i : {x // x ∈ st.activeSet}, ‖rStored₁ i - ((st.site i.1).rExact +
          firstResetZ (1 / (K * Real.log (2 / st.t))) st i)‖ ≤ st.t ^ (5000 : ℕ)) →
        ∃ An : PreResetAnalytic P H s st (firstResetZ (1 / (K * Real.log (2 / st.t))) st) rStored₁,
          M₀ * An.θ₁ ≤ C_b * rootEps st.t ∧
          (2 * P.M_aux + 2 * st.t * An.C_r_pre + st.t * An.θ₁) * An.θ₁ ≤ C_b * rootEps st.t ∧
          MidRoom κ_mid ρ_mid (dMid P H C₁' (s + 1)) ((1 + C_b * rootEps st.t) * C_s)
            (updateActiveR st (fun i => (st.site i.1).rExact +
              firstResetZ (1 / (K * Real.log (2 / st.t))) st i) rStored₁) := by
  let M₁ : ℝ := M₀ + (2 * M_aux + 2 * C_r + 1)
  obtain ⟨C₀, R_F, K, Ca, C_D, hC₀, hRF, hK, hCa, hCD, Hlag⟩ := first_reset_inputs_of_lag c_r c_A M_G
    C_A M_aux C_r ρ C_met c_ell Λ₀ C_ρ₀ M₁ hcr hcA hCA hMa hCr hρ0 hρ1 hcell hΛ₀ hCρ₀ (by positivity)
  obtain ⟨Cb₂, hCb₂, Hroom⟩ := first_reset_room_survives c_r c_A M_G C_A M_aux C_r (Ca + C_D) κ_sw
    κ_mid ρ_sw ρ_mid hcr hcA hMG hCA hMa hCr (by linarith) hκ0 hκ hρm
  obtain ⟨Cb₃, hCb₃, Hsharp⟩ := first_reset_sharp_room c_r c_A M_aux C_r Ca C₁ C₁' hcr hcA hMa hCr
    (by linarith) hC₁ hC₁'
  refine ⟨C₀, K, Ca + Cb₂ + Cb₃, C_D, hC₀, hK, by linarith, hCD, ?_⟩
  intro P H s st C g1 g2 g3 g4 g5 g6 g7 g8 g9 hell ha Λ C_ρ D C_s hlag hrm hθ hψ hMd hsmall c_κ₀ C_κ₀
    hκ₀ hκlo hκhi rStored₁ hstored
  have ht : 0 < st.t := by rw [C.ht_sw]; exact H.clock_pos _
  have ht1 : st.t ≤ 1 := by rw [C.ht_sw]; exact H.clock_le_one _
  have hx := rootEps_pos ht ht1
  have k1 : Ca * rootEps st.t ≤ (Ca + Cb₂ + Cb₃) * rootEps st.t :=
    mul_le_mul_of_nonneg_right (by linarith) hx.le
  have k2 : Cb₂ * rootEps st.t ≤ (Ca + Cb₂ + Cb₃) * rootEps st.t :=
    mul_le_mul_of_nonneg_right (by linarith) hx.le
  have k3 : Cb₃ * rootEps st.t ≤ (Ca + Cb₂ + Cb₃) * rootEps st.t :=
    mul_le_mul_of_nonneg_right (by linarith) hx.le
  obtain ⟨I, hθL, hθx, hθM, hψx⟩ := Hlag P H s st C g1 g2 g3 g4 g5 g6 g7 g8 g9 hell ha Λ C_ρ hlag.Λ_nn
    hlag.Λ_le hlag.Cρ_nn hlag.Cρ_le hlag.sup hlag.bPlus hθ hψ hMd.ge (k1.trans hsmall) c_κ₀ C_κ₀ hκ₀
    (by linarith) (by linarith)
  have hθ0 := C.hθ0
  have hθ1 : C.θ₁ ≤ 1 := hθx.trans (k1.trans hsmall)
  have hCDx : 0 ≤ C_D * rootEps st.t := mul_nonneg hCD hx.le
  have hy : 0 ≤ st.t ^ psiExp * Real.log (2 / st.t) :=
    mul_nonneg (Real.rpow_nonneg ht.le _) (by linarith [log_two_div_ge ht ht1])
  have hM1 : M₀ * C.θ₁ + (2 * M_aux + 2 * C_r + 1) * C.θ₁ ≤ Ca * rootEps st.t := by
    calc _ = M₁ * C.θ₁ := by simp only [M₁]; ring
      _ ≤ _ := hθM
  have hLA : (2 * P.M_aux + 2 * st.t * C.C_r_pre + st.t * C.θ₁) * C.θ₁ ≤
      (2 * M_aux + 2 * C_r + 1) * C.θ₁ := by
    have hC1 : 0 ≤ C.C_r_pre := by linarith [C.hcr_pos, C.hcr_le]
    have hC2 : C.C_r_pre ≤ C_r := by linarith [C.hr_margin.2]
    have a1 : st.t * C.C_r_pre ≤ 1 * C_r := mul_le_mul ht1 hC2 hC1 zero_le_one
    have a2 : st.t * C.θ₁ ≤ 1 * 1 := mul_le_mul ht1 hθ1 hθ0 zero_le_one
    exact mul_le_mul_of_nonneg_right (by linarith) hθ0
  have n1 : 0 ≤ M₀ * C.θ₁ := mul_nonneg hM₀ hθ0
  have n2 : 0 ≤ (2 * M_aux + 2 * C_r + 1) * C.θ₁ := by positivity
  let An : PreResetAnalytic P H s st (firstResetZ (1 / (K * Real.log (2 / st.t))) st) rStored₁ :=
    preResetAnalytic_firstResetZ C hell ha I rStored₁ hstored
  have hr := Hroom P H s st _ rStored₁ An g1 g2 g3 g4 g5 g8 hell ha
    (show C.θ₁ ≤ (Ca + C_D) * rootEps st.t by linarith)
    (show C.ψ₁ ≤ (Ca + C_D) * (st.t ^ psiExp * Real.log (2 / st.t)) by
      linarith [mul_nonneg hCD hy])
    (show C.M_diag ≤ Ca + C_D by
      rw [hMd]; linarith [mul_le_mul_of_nonneg_left hθ1 hCD])
    (k2.trans hsmall) hrm.room.fourth hrm.room.shifted
  obtain ⟨-, hD', hC', hS⟩ := Hsharp P H s st _ rStored₁ An g1 g2 g4 g5 hell ha hθL (k3.trans hsmall)
    D C_s hrm.D_nn hrm.Cs_nn hrm.D_le hrm.room.sharp
  refine ⟨An, show M₀ * C.θ₁ ≤ _ by linarith,
    show (2 * P.M_aux + 2 * st.t * C.C_r_pre + st.t * C.θ₁) * C.θ₁ ≤ _ by linarith,
    ⟨hr.1, hr.2, hS.mono hD' (hC'.trans ?_) ht.le⟩⟩
  exact mul_le_mul_of_nonneg_right (by linarith) hrm.Cs_nn

/-! ## The mass-aware execution -/

section ExecM

open Multiscale

/-- **The first reset of the mass-aware execution.** The parameter bounds are on `P` alone; the core is
over the stage-`(s+1)` buffered parameters. `K` is fixed before everything else, and the reset radius
of stage `s` is `1/(K log(2/H.clock (s+1)))`. -/
theorem execM_first_reset
    (c_r c_A M_G C_A M_aux C_r ρ C_met c_ell Λ₀ C_ρ₀ κ_sw κ_mid ρ_sw ρ_mid C₁ C₁' : ℝ)
    (hcr : 0 < c_r) (hcA : 0 < c_A) (hMG : 0 ≤ M_G) (hCA : 0 ≤ C_A) (hMa : 0 ≤ M_aux) (hCr : 0 ≤ C_r)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hcell : 0 < c_ell) (hΛ₀ : 0 ≤ Λ₀) (hCρ₀ : 0 ≤ C_ρ₀)
    (hκ0 : 0 ≤ κ_sw) (hκ : κ_sw < κ_mid) (hρm : ρ_sw < ρ_mid) (hC₁ : 0 ≤ C₁) (hC₁' : C₁ < C₁') :
    ∃ C₀ K C_b C_D : ℝ, 1 ≤ C₀ ∧ 0 < K ∧ 1 ≤ C_b ∧ 0 ≤ C_D ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P), c_r ≤ P.c_r → c_A ≤ P.c_A → P.C_A ≤ C_A →
        P.M_aux ≤ M_aux → P.C_r ≤ C_r → P.ρ_shift ≤ ρ → P.C_met ≤ C_met → c_ell ≤ P.c_ell →
        κ_mid ≤ kappaMid P.q → ρ_mid ≤ rhoMid P →
        ∀ (Bf : StageBuffers P H) (hO : StageBuffersOrd Bf) (π : Buf0.Par) (PrivCoord : Type)
          (PrivVal : PrivCoord → Type) (D : ExecDataM P H PrivCoord PrivVal)
          (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (η : Torus3D H.L → Bool)
          (st_in : ℝ → GlobalStageState H.L) (E : ℝ) (rS : ℝ → Torus3D H.L → ℂ)
          (C : PreResetCore (bufP Bf hO (s.val + 1)) (bufH H hO (s.val + 1)) s.val
            (execSweepStateM (P := P) (H := H) D ω s st_in E)),
        let st := execSweepStateM (P := P) (H := H) D ω s st_in E
        let ε := C_b * rootEps (H.clock (s.val + 1))
        D.resetRad s = 1 / (K * Real.log (2 / H.clock (s.val + 1))) → C.M_G ≤ M_G →
        (∀ i ∈ st.activeSet, P.c_ell ≤ (st.site i).ℓ) →
        (∀ i ∈ st.activeSet, |(st.site i).a| ≤ Bf.M_aux (s.val + 1)) →
        ∀ Λ C_ρ Ds Cs : ℝ, SweepLag H s.val st Λ C_ρ Λ₀ C_ρ₀ →
        SweepRoom H s.val st κ_sw ρ_sw C₁ Ds Cs →
        C.θ₁ = 2 * resetCinv C₀ (H.clock (s.val + 1)) * (Λ * H.clock s.val ^ lagExp) →
        C.ψ₁ = 2 * resetCinv C₀ (H.clock (s.val + 1)) * lagBPlus H s.val Λ C_ρ →
        C.M_diag = C_D * C.θ₁ → ε ≤ 1 →
        ∀ c_κ₀ C_κ₀ : ℝ,
        (∀ i ∈ st.activeSet, (st.site i).kind = .coupled →
          let κ := ((st.site i).a : ℂ) + ((st.site i).rExact)⁻¹
          c_κ₀ ≤ -κ.im ∧ -κ.im ≤ C_κ₀ ∧ ‖κ‖ ≤ C_κ₀) →
        Bf.c_κ (s.val + 1) ≤ c_κ₀ - ε → C_κ₀ + ε ≤ Bf.C_κ (s.val + 1) →
        (∀ i ∈ st.activeSet, ‖st.siteA i - 1‖ + ε ≤ Bf.A1 (s.val + 1)) →
        (1 + ε) * Cs ≤ csMid P π (s.val + 1) →
        (∀ i : {x // x ∈ st.activeSet}, ‖rS E i.1 - ((st.site i.1).rExact +
          execZM (P := P) (H := H) D ω s st_in E i)‖ ≤ st.t ^ (5000 : ℕ)) →
        (∃ An : PreResetAnalytic (bufP Bf hO (s.val + 1)) (bufH H hO (s.val + 1)) s.val st
            (execZM (P := P) (H := H) D ω s st_in E) (fun i => rS E i.1),
          ∀ i ∈ st.activeSet, ‖st.siteA i - 1‖ +
            (2 * Bf.M_aux (s.val + 1) + 2 * st.t * An.C_r_pre + st.t * An.θ₁) * An.θ₁ ≤
              Bf.A1 (s.val + 1)) ∧
        midRoom P H π C₁' (s.val + 1) η (execNextWith (P := P) (H := H) D ω s st_in rS E) := by
  obtain ⟨C₀, K, C_b, C_D, hC₀, hK, hCb, hCD, Hc⟩ := first_reset_complete c_r c_A M_G C_A M_aux C_r ρ
    C_met c_ell Λ₀ C_ρ₀ 0 κ_sw κ_mid ρ_sw ρ_mid C₁ C₁' hcr hcA hMG hCA hMa hCr hρ0 hρ1 hcell hΛ₀ hCρ₀
    le_rfl hκ0 hκ hρm hC₁ hC₁'
  refine ⟨C₀, K, C_b, C_D, hC₀, hK, hCb, hCD, ?_⟩
  intro P H g1 g2 g3 g4 g5 g6 g7 g9 hκm hρm' Bf hO π PrivCoord PrivVal D ω s η st_in E rS C st ε hrad g8
    hell ha Λ C_ρ Ds Cs hlag hroom hθ hψ hMd hsmall c_κ₀ C_κ₀ hκ₀ hκlo hκhi hA1 hCs hstored
  have htc : st.t = H.clock (s.val + 1) := C.ht_sw
  have ht0 : 0 ≤ st.t := by rw [htc]; exact (H.clock_pos _).le
  have hz : execZM (P := P) (H := H) D ω s st_in E =
      firstResetZ (P := bufP Bf hO (s.val + 1)) (H := bufH H hO (s.val + 1))
        (1 / (K * Real.log (2 / st.t))) st := by
    rw [htc, ← hrad]; rfl
  have hεt : C_b * rootEps st.t = ε := by rw [htc]
  obtain ⟨An, -, hLA, hM⟩ := Hc (bufP Bf hO (s.val + 1)) (bufH H hO (s.val + 1)) s.val st C
    (g1.trans (Bf.hc_r _)) (g2.trans (Bf.hc_A _)) ((Bf.hC_A _).trans g3) ((Bf.hM_aux _).trans g4)
    ((Bf.hC_r _).trans g5) g6 g7 g8 g9 hell ha Λ C_ρ Ds Cs
    ⟨hlag.Λ_nn, hlag.Λ_le, hlag.Cρ_nn, hlag.Cρ_le, hlag.sup, hlag.bPlus⟩
    ⟨hroom.D_nn, hroom.Cs_nn, hroom.D_le, hroom.room⟩
    (by rw [htc]; exact hθ) (by rw [htc]; exact hψ) hMd (by rw [hεt]; exact hsmall) c_κ₀ C_κ₀ hκ₀
    (by rw [hεt]; exact hκlo) (by rw [hεt]; exact hκhi) (fun i => rS E i.1)
    (fun i => by rw [← hz]; exact hstored i)
  rw [hεt] at hLA hM
  rw [← hz] at hM
  refine ⟨?_, ?_⟩
  · rw [hz]
    refine ⟨An, fun i hi => ?_⟩
    exact (add_le_add le_rfl hLA).trans (hA1 i hi)
  · have hpt : 0 ≤ st.t ^ (1 + Freedman.deltaPar) := Real.rpow_nonneg ht0 _
    exact ⟨fun i => (hM.fourth i).trans (mul_le_mul_of_nonneg_right hκm hpt),
      Traces.opNormLe_mono hM.shifted hρm', hM.sharp.mono le_rfl hCs ht0⟩

end ExecM

end

end Anderson3D.GapAReset2
