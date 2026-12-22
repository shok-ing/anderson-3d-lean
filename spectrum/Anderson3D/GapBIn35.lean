import Anderson3D.GapBIn34
import Anderson3D.GapBIn27

/-!
# Part B: the far part of the energy record of one trial, summed over its slots

* `trial_massP`: the comparison weights of a trial are at most `C_r / c_A`.
* `trial_far_sum`: the far parts of all slot steps of a trial up to a prefix `k`, with one constant for
  all steps, are at most `k` times `farStepC` times the far energy of the tile.  The inputs are the caps
  at the prefixes up to `k` only, so it applies to a trial which is not known to finish.
-/

namespace Anderson3D.GapBIn

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.GapA.Exec
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open AndersonTools TrialUpdates

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {A₀ : Finset (Torus3D H.L)} {c : FarConst} {st0 : GlobalStageState H.L}
  {mass0 : Torus3D H.L → ℝ} {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}
  {base : Torus3D H.L → ℂ} {kM : ℕ}

/-- Cap of the comparison weights. -/
def pCap (P : ScaleParams) : ℝ := P.C_r / P.c_A

/-- **Comparison weights along a trial.** -/
theorem trial_massP {Rv η C0 : ℝ} (hC0 : 0 ≤ C0) (hcs : CoordSmall P H η) (hcv : ConvSmall T Rv η)
    (hS : EntrySites T Rv η C0 σ₀ st0 mass0) (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM)
    {k : ℕ} (hk : k ≤ kM) :
    ∀ i ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act,
      0 ≤ massP (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)) i ∧
        massP (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)) i ≤ pCap P := fun i hi => by
  have hi' : i ∈ (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSet := by
    rwa [show (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act = _ from ofAcc_act _ _ _] at hi
  have hO := siteOK_of_stInv hcs (entryCoord_init hC0 hcv hS)
    (runTileFreeM_inv T st0 mass0 σ₀ A_pass ω k (hk.trans h.le) (h.no_alarm k hk)) i
    (Finset.mem_filter.1 hi').2
  have hA : P.c_A ≤ ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).A i‖ := by
    rw [ofExec_A hi']; exact hO.A_lo
  have h1 : 0 ≤ ((runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.site i).rExact.im :=
    P.hcr_pos.le.trans hO.r_lo
  have h2 : ((runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.site i).rExact.im ≤ P.C_r :=
    (Complex.im_le_norm _).trans hO.r_hi
  exact ⟨div_nonneg h1 (norm_nonneg _), div_le_div₀ (h1.trans h2) h2 P.hcA_pos hA⟩

/-- A deletion step creates no alive port. -/
theorem step_alive {st pre : TileExecState P H T} {V : Finset (PortIdx T)} {Z : Finset (Torus3D H.L)}
    (hKQ : T.K_0 ⊆ T.Q_0) (hZ : StepData st pre V Z) (hI : SlotInv T mass0 st)
    (hI' : SlotInv T mass0 pre) : portAlive A₀ (ofExec T pre) ⊆ portAlive A₀ (ofExec T st) := by
  have hact : (ofExec T st).act = st.curSt.activeSet := ofAcc_act _ _ _
  have hact' : (ofExec T pre).act = pre.curSt.activeSet := ofAcc_act _ _ _
  refine alive_mono (by rw [hact, hact']; exact hZ.act) fun i hi hi1 => ?_
  rw [hact'] at hi
  have hi0 := hZ.act hi
  by_cases hz : i ∈ Z
  · obtain h6 | h6 := hI.twoMass.act i (by rw [hact]; exact hi0)
    · exact h6
    · exfalso
      rw [exec_mass, ite_eq_left hi0] at h6
      rw [exec_mass, ite_eq_left hi] at hi1
      by_cases hsl : i ∈ T.slotList
      · rcases hI'.slot i hsl hi with ⟨g1, -⟩ | ⟨-, g2⟩
        · rcases hI.slot i hsl hi0 with ⟨g3, g4⟩ | ⟨g3, -⟩
          · exact P.hq_lt1.ne (h6.symm.trans g4)
          · have hbit := hZ.mass (bitPortOf T i (hKQ (hZ.Z_K0 hz)))
            unfold tilePortMass2 at hbit
            dsimp only at hbit
            rw [portSite_bitPortOf, portIsBit_bitPortOf] at hbit
            simp only [hi, hi0, g1, g3, not_true_eq_false, ↓reduceIte, ite_self] at hbit
            exact P.hw_pos.ne' hbit
        · exact P.hq_lt1.ne (g2.symm.trans hi1)
      · have g1 := (hI'.other i hsl hi).2
        have g2 := (hI.other i hsl hi0).2
        exact P.hq_lt1.ne (h6.symm.trans (g2.trans (g1.symm.trans hi1)))
  · have hm : (ofExec T pre).mass i = (ofExec T st).mass i := by
      obtain ⟨k1, k2⟩ := hZ.off i hz
      exact ofAcc_mass_of_eq (by rw [k1]) k2
    rw [← hm]; exact hi1

/-- **Far parts of a trial up to the prefix `k`.** `Ms` is any step sequence which contains the trial;
the constant `v z₀` is the same for all steps. -/
theorem trial_far_sum (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM) (hKQ : T.K_0 ⊆ T.Q_0)
    {k : ℕ} (hk : k ≤ kM) {Pm : ℝ} (hP : ∀ j ≤ k, ∀ i ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)).act,
      0 ≤ massP (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)) i ∧
        massP (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)) i ≤ Pm)
    {μ R Nk : ℝ} (hμ : 0 < μ) (hν : c.ν = 2 * μ) (hcard : (T.K_0.card : ℝ) ≤ Nk)
    (hR : ∀ x, x ∉ T.Q_0 → ∀ z ∈ T.K_0, R ≤ dR x z) {b : ℕ} {Ms : ℕ → MassState H.L}
    (hMs : ∀ m ≤ k, Ms (b + (m + 1)) = ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass m ω))
    {z₀ : Torus3D H.L} (hz : z₀ ∈ T.K_0) (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ)
    (v : Torus3D H.L → ℂ) :
    ∑ m ∈ Finset.range k,
      (|stepFar (P := P) A₀ T (Ms (b + (m + 1))) (Ms (b + (m + 1 + 1))) f| +
        crossE (boxQ A₀ T) (stepDel A₀ (Ms (b + (m + 1))) (Ms (b + (m + 1 + 1))))
          (portWt (P := P) A₀ (Ms (b + (m + 1)))) (portAlive A₀ (Ms (b + (m + 1 + 1)))) f (v z₀)) ≤
      k * (farStepC (wtC c.κ Pm) μ R Nk * farPhi μ T.K_0 T.Q_0 f v) := by
  classical
  have hNk : 0 ≤ Nk := (Nat.cast_nonneg _).trans hcard
  have hΦ := mul_nonneg (farStepC_nn (R := R) (wtC_nn c.κ Pm) hμ hNk) (farPhi_nn μ T.K_0 T.Q_0 f v)
  have hstep : ∀ m ∈ Finset.range k,
      (|stepFar (P := P) A₀ T (Ms (b + (m + 1))) (Ms (b + (m + 1 + 1))) f| +
        crossE (boxQ A₀ T) (stepDel A₀ (Ms (b + (m + 1))) (Ms (b + (m + 1 + 1))))
          (portWt (P := P) A₀ (Ms (b + (m + 1)))) (portAlive A₀ (Ms (b + (m + 1 + 1)))) f (v z₀)) ≤
      farStepC (wtC c.κ Pm) μ R Nk * farPhi μ T.K_0 T.Q_0 f v := fun m hm => by
    have hm' := Finset.mem_range.1 hm
    rw [hMs m hm'.le, hMs (m + 1) hm']
    rcases trial_step_cases h (hm'.trans_le hk) with ⟨h1, -, -⟩ | ⟨pre, V, Z, hZ, -, hIp, hE, -, -, hF⟩
    · rw [h1]
      have e1 : stepDel A₀ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass m ω))
          (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass m ω)) = ∅ := by unfold stepDel; simp
      rw [e1]
      unfold stepFar crossE
      rw [sub_self, abs_zero, Finset.sum_empty, add_zero]
      exact hΦ
    · have hSm := slotInv_run (ω := ω) (σ₀ := σ₀) (A_pass := A_pass) h.slot_one h.two
        ((hm'.le.trans hk).trans h.le) (h.no_alarm m (hm'.le.trans hk))
      have hP' := hP (m + 1) hm'
      rw [hE] at hP' ⊢
      refine slot_far_le hF hZ.Z_K0 (step_alive hKQ hZ hSm hIp) (hP m hm'.le) hP' hμ hν
        hcard hR hz f v
  refine (Finset.sum_le_sum hstep).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end

end Anderson3D.GapBIn
