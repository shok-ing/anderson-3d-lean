import Anderson3D.GapALegalFormStepE
import Anderson3D.GapALegalFormMid
import Anderson3D.GapAPreBroadEntry
import Anderson3D.GapALegalFormCaps

/-!
# Part A, O1: the row sums of the energy weights (Ward identity)

`rowM M x` is the row sum of the energy weights at the site `x`, over all surviving sites. By the Ward
identity on the torus it depends on the data of `x` and on `res x x` only, up to the diagonal entry.
`rowM_diff`: if the data of `x` are the same in two states, the change of the row is bounded by the
change of the lag `U` and by a term `O(t)`.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec Anderson3D.OrdinaryTile.GapAPre
open AndersonTools TrialUpdates
open scoped Matrix

noncomputable section

section State

variable {L : ℕ} [NeZero L] {M M' : MassState L}

/-- Row sum of the energy weights at a site. -/
def rowM (M : MassState L) (x : Torus3D L) : ℝ :=
  ∑ j ∈ M.act, M.mass j * (massP M x * massP M j * ‖massK M x j‖)

lemma massP_mul {i : Torus3D L} (hA : M.A i ≠ 0) : massP M i * ‖M.A i‖ = (M.site i).rExact.im := by
  unfold massP pSite
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.2 hA)

/-- The row in terms of `res x x`. -/
theorem rowM_eq (hL : 3 ≤ L) (hU : IsUnit M.op.det) (ht : 0 ≤ M.t) (hA : ∀ i ∈ M.act, M.A i ≠ 0)
    {x : Torus3D L} (hx : x ∈ M.act) :
    rowM M x = (M.site x).rExact.im * (M.res x x).im -
      M.mass x * (M.t * ((M.site x).rExact.im * ‖M.res x x‖) ^ 2) +
        M.mass x * (massP M x ^ 2 * ‖massK M x x‖) := by
  have hpt : ∀ j ∈ M.act, M.mass j * (massP M x * massP M j * ‖massK M x j‖) =
      (M.site x).rExact.im * (M.mass j * M.t * (M.site j).rExact.im * ‖M.res x j‖ ^ 2) +
        if j = x then M.mass x * (massP M x ^ 2 * ‖massK M x x‖) -
          M.mass x * (M.t * ((M.site x).rExact.im * ‖M.res x x‖) ^ 2) else 0 := fun j hj => by
    by_cases h : j = x
    · subst h; rw [ite_eq_left rfl]; ring
    · rw [ite_eq_right h, add_zero, ← massP_mul (hA x hx), ← massP_mul (hA j hj)]
      unfold massK
      rw [ite_eq_right (Ne.symm h), norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ht]
      ring
  unfold rowM
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← ward_row hL hU x,
    Finset.sum_ite_eq' M.act x, ite_eq_left hx]
  ring

/-- **Change of the row at an unchanged site.** -/
theorem rowM_diff (hL : 3 ≤ L) (hU : IsUnit M.op.det) (hU' : IsUnit M'.op.det) (ht : 0 ≤ M.t)
    (htt : M'.t = M.t) (hA : ∀ i ∈ M.act, M.A i ≠ 0) (hA' : ∀ i ∈ M'.act, M'.A i ≠ 0) {x : Torus3D L}
    (hx : x ∈ M.act) (hx' : x ∈ M'.act) (hc : MassState.CoreEq (M'.site x) (M.site x))
    (hm : M'.mass x = M.mass x) (hm0 : 0 ≤ M.mass x) (hm1 : M.mass x ≤ 1) {u Pm Cr g κ : ℝ}
    (hu : ‖M'.U x - M.U x‖ ≤ u) (hP0 : 0 ≤ massP M x) (hP : massP M x ≤ Pm)
    (hr0 : 0 ≤ (M.site x).rExact.im) (hr : (M.site x).rExact.im ≤ Cr)
    (hg : ‖M.res x x‖ ≤ g) (hg' : ‖M'.res x x‖ ≤ g)
    (hκ : ‖massWd M x‖ ≤ κ) (hκ' : ‖massWd M' x‖ ≤ κ) :
    |rowM M' x - rowM M x| ≤ Pm * u + 2 * M.t * ((Cr * g) ^ 2 + (Pm * κ) ^ 2) := by
  have hAx : M'.A x = M.A x := by
    obtain ⟨h1, h2, h3, h4⟩ := hc
    unfold MassState.A; rw [h1, h2, h3, h4, hm, htt]
  have hrx : (M'.site x).rExact = (M.site x).rExact := hc.2.2.2
  have hPx : massP M' x = massP M x := by unfold massP; rw [hrx, hAx]
  have hrho : M'.rho x = M.rho x := MassState.rho_congr hc
  rw [rowM_eq hL hU ht hA hx, rowM_eq hL hU' (htt ▸ ht) hA' hx', hPx, hrx, hm, htt]
  -- the diagonal of the resolvent
  have h1 : |(M.site x).rExact.im * (M'.res x x).im - (M.site x).rExact.im * (M.res x x).im| ≤
      Pm * u := by
    rw [← mul_sub, ← Complex.sub_im, ← massP_mul (hA x hx), abs_mul, abs_mul, abs_of_nonneg hP0,
      abs_of_nonneg (norm_nonneg _), mul_assoc]
    have h2 : ‖M.A x‖ * |(M'.res x x - M.res x x).im| ≤ u := by
      refine (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (norm_nonneg _)).trans ?_
      rw [← norm_mul]
      have h3 : M.A x * (M'.res x x - M.res x x) = M'.U x - M.U x := by
        rw [M'.U_eq, M.U_eq, hAx, hrho]; ring
      rw [h3]; exact hu
    exact mul_le_mul hP h2 (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (hP0.trans hP)
  have hsmall : ∀ N : MassState L, ‖N.res x x‖ ≤ g → 0 ≤ M.mass x * (M.t * ((M.site x).rExact.im * ‖N.res x x‖) ^ 2) ∧
      M.mass x * (M.t * ((M.site x).rExact.im * ‖N.res x x‖) ^ 2) ≤ M.t * (Cr * g) ^ 2 := fun N hN => by
    have h2 : ((M.site x).rExact.im * ‖N.res x x‖) ^ 2 ≤ (Cr * g) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hr0 (norm_nonneg _))
        (mul_le_mul hr hN (norm_nonneg _) (hr0.trans hr)) 2
    refine ⟨by positivity, (mul_le_of_le_one_left (by positivity) hm1).trans ?_⟩
    exact mul_le_mul_of_nonneg_left h2 ht
  have hdiag : ∀ N : MassState L, N.t = M.t → ‖massWd N x‖ ≤ κ → 0 ≤ M.mass x * (massP M x ^ 2 * ‖massK N x x‖) ∧
      M.mass x * (massP M x ^ 2 * ‖massK N x x‖) ≤ M.t * (Pm * κ) ^ 2 := fun N hN hk => by
    have h2 : ‖massK N x x‖ = M.t * ‖massWd N x‖ ^ 2 := by
      unfold massK
      rw [ite_eq_left rfl, norm_mul, norm_pow, Complex.norm_real, hN, Real.norm_of_nonneg ht]
    have h3 : (massP M x * ‖massWd N x‖) ^ 2 ≤ (Pm * κ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hP0 (norm_nonneg _))
        (mul_le_mul hP hk (norm_nonneg _) (hP0.trans hP)) 2
    refine ⟨by positivity, (mul_le_of_le_one_left (by positivity) hm1).trans ?_⟩
    rw [h2]
    calc massP M x ^ 2 * (M.t * ‖massWd N x‖ ^ 2) = M.t * (massP M x * ‖massWd N x‖) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 ht
  obtain ⟨a1, a2⟩ := hsmall M hg
  obtain ⟨a3, a4⟩ := hsmall M' hg'
  obtain ⟨a5, a6⟩ := hdiag M rfl hκ
  obtain ⟨a7, a8⟩ := hdiag M' htt hκ'
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

lemma massP_core (htt : M'.t = M.t) {x : Torus3D L} (hc : MassState.CoreEq (M'.site x) (M.site x))
    (hm : M'.mass x = M.mass x) : massP M' x = massP M x := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  unfold massP MassState.A; rw [h1, h2, h3, h4, hm, htt]

/-- Part of the row outside a set. -/
def rowOut (Q0 : Finset (Torus3D L)) (M : MassState L) (x : Torus3D L) : ℝ :=
  ∑ j ∈ M.act \ Q0, M.mass j * (massP M x * massP M j * ‖massK M x j‖)

/-- **Change of the outer part of a row in one deletion step.** -/
theorem rowOut_step {c : FarConst} {Z K0 Q0 : Finset (Torus3D L)} (h : FarStep c Z M M') (hZK : Z ⊆ K0)
    (hKQ : K0 ⊆ Q0) {x : Torus3D L} (hx : x ∈ M'.act)
    (hc : MassState.CoreEq (M'.site x) (M.site x)) (hm : M'.mass x = M.mass x)
    (hm1 : ∀ i ∈ M.act, 0 ≤ M.mass i ∧ M.mass i ≤ 1) {Pm : ℝ}
    (hP : ∀ i ∈ M.act, 0 ≤ massP M i ∧ massP M i ≤ Pm) :
    |rowOut Q0 M' x - rowOut Q0 M x| ≤
      Pm ^ 2 * (4 * c.κ ^ 2) * (expSum c.ν K0 x * ∑ j ∈ Q0ᶜ, expSum c.ν K0 j) := by
  have hZQ : ∀ j, j ∉ Q0 → j ∉ Z := fun j hj hz => hj (hKQ (hZK hz))
  have hact : M'.act \ Q0 = M.act \ Q0 := by
    ext j
    simp only [Finset.mem_sdiff]
    exact and_congr_left fun hj => MassState.act_iff_of_core (h.off j (hZQ j hj)).1
  have hxM := h.act_sub hx
  have hPm : 0 ≤ Pm := (hP x hxM).1.trans (hP x hxM).2
  have he : ∀ i, 0 ≤ expSum c.ν K0 i := expSum_nonneg _ _
  have hmono : ∀ i, expSum c.ν Z i ≤ expSum c.ν K0 i := fun i =>
    Finset.sum_le_sum_of_subset_of_nonneg hZK fun _ _ _ => (Real.exp_pos _).le
  unfold rowOut
  rw [hact, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ j ∈ M.act \ Q0, |M'.mass j * (massP M' x * massP M' j * ‖massK M' x j‖) -
      M.mass j * (massP M x * massP M j * ‖massK M x j‖)| ≤
        Pm ^ 2 * (4 * c.κ ^ 2) * (expSum c.ν K0 x * expSum c.ν K0 j) := fun j hj => by
    obtain ⟨hjM, hjQ⟩ := Finset.mem_sdiff.1 hj
    obtain ⟨g1, g2⟩ := h.off j (hZQ j hjQ)
    have hjM' : j ∈ M'.act := (MassState.act_iff_of_core g1).2 hjM
    rw [massP_core h.t_eq hc hm, massP_core h.t_eq g1 g2, g2, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
      abs_of_nonneg (hm1 j hjM).1, abs_of_nonneg (mul_nonneg (hP x hxM).1 (hP j hjM).1)]
    have h1 : |‖massK M' x j‖ - ‖massK M x j‖| ≤ 4 * c.κ ^ 2 * (expSum c.ν K0 x * expSum c.ν K0 j) :=
      (abs_norm_sub_norm_le _ _).trans ((h.massK_change hx hjM').trans
        (mul_le_mul_of_nonneg_left (mul_le_mul (hmono x) (hmono j) (expSum_nonneg _ _ _) (he x))
          (by positivity)))
    have h2 : massP M x * massP M j ≤ Pm ^ 2 := by
      rw [pow_two]; exact mul_le_mul (hP x hxM).2 (hP j hjM).2 (hP j hjM).1 hPm
    refine (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (hP x hxM).1 (hP j hjM).1) (abs_nonneg _))
      (hm1 j hjM).2).trans ?_
    calc _ ≤ Pm ^ 2 * (4 * c.κ ^ 2 * (expSum c.ν K0 x * expSum c.ν K0 j)) :=
          mul_le_mul h2 h1 (abs_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (he x)) (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => Finset.mem_compl.2 (Finset.mem_sdiff.1 hj).2) fun _ _ _ => he _

/-- The outer row sizes are exponentially small. -/
lemma sum_out_le {μ R : ℝ} (hμ : 0 < μ) {K0 Q0 : Finset (Torus3D L)}
    (hR : ∀ x, x ∉ Q0 → ∀ z ∈ K0, R ≤ dR x z) :
    ∑ j ∈ Q0ᶜ, expSum (2 * μ) K0 j ≤ Real.exp (-(μ * R)) * (K0.card * Zsum μ) := by
  refine (Finset.sum_le_sum fun j hj => expSum_far hμ.le (hR j (Finset.mem_compl.1 hj))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_expSum_le hμ K0 _) (Real.exp_pos _).le

end State

/-! ### The rows of the tile weights along a trial -/

section Tile

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- The row of the tile weights is the row of the site without its outer part. -/
theorem tileRow_eq {e : Torus3D H.L → ℝ} {st : TileExecState P H T} (hO : ExecOK T st)
    (hI : SlotInv T e st) {a : PortIdx T} (ha : portSite T a ∈ (ofExec T st).act) :
    tileRow T st a = tilePortMass2 T st a *
      (rowM (ofExec T st) (portSite T a) - rowOut T.Q_0 (ofExec T st) (portSite T a)) := by
  classical
  set M := ofExec T st with hM
  set x := portSite T a with hx
  let F : Torus3D H.L → ℝ := fun y => massP M x * massP M y * ‖siteK M x y‖
  have h1 : tileRow T st a = tilePortMass2 T st a * ∑ b, tilePortMass2 T st b * F (portSite T b) := by
    unfold tileRow
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [GapAPre.portW_site hO hI.mass2_nn]; ring
  have h2 : ∑ b, tilePortMass2 T st b * F (portSite T b) =
      ∑ y, (∑ b, if portSite T b = y then tilePortMass2 T st b else 0) * F y := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [ite_mul]
  have h3 : ∑ y, (∑ b, if portSite T b = y then tilePortMass2 T st b else 0) * F y =
      ∑ y ∈ M.act ∩ T.Q_0, M.mass y * (massP M x * massP M y * ‖massK M x y‖) := by
    rw [← Finset.sum_subset (Finset.subset_univ (M.act ∩ T.Q_0))]
    · refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.1 hy
      rw [sum_tile_ports hI y, ite_eq_left hy2]
      change _ * (massP M x * massP M y * ‖siteK M x y‖) = _
      unfold siteK
      rw [Matrix.of_apply, ite_eq_left ⟨ha, hy1⟩]
    · intro y _ hy
      rw [sum_tile_ports hI y]
      by_cases hQ : y ∈ T.Q_0
      · have hna : y ∉ M.act := fun h => hy (Finset.mem_inter.2 ⟨h, hQ⟩)
        rw [ite_eq_left hQ, hI.twoMass.off y hna, zero_mul]
      · rw [ite_eq_right hQ, zero_mul]
  rw [h1, h2, h3]
  congr 1
  unfold rowM rowOut
  rw [← Finset.sum_inter_add_sum_sdiff M.act T.Q_0]; ring

section Run

variable {c : FarConst} {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}
  {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T} {base : Torus3D H.L → ℂ} {kM : ℕ}

/-- A surviving site which is not a slot keeps its data during the trial. -/
lemma trial_site (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM) {k : ℕ} (hk : k ≤ kM)
    {x : Torus3D H.L} (hs : x ∉ T.slotList)
    (hx : x ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act) :
    (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.site x = preSiteM T st0 mass0 x := by
  have hact : (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act =
      (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSet := ofAcc_act _ _ _
  have hI := (runTileFreeM_inv T st0 mass0 σ₀ A_pass ω k (hk.trans h.le) (h.no_alarm k hk)).1.site x
  rw [hact] at hx
  have hnt := mem_actSet.1 hx
  revert hI hnt
  generalize (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.site x = cur
  generalize (runTileFreeM T st0 mass0 σ₀ A_pass k ω).portMass x = pm
  intro hI hnt
  cases hI with
  | keep _ => rfl
  | coup hs' _ _ _ => exact absurd hs' hs
  | aux hs' _ _ _ => exact absurd hs' hs
  | term x' _ _ _ _ _ sd h1 _ _ => exact absurd h1 hnt

/-- A site which survives a prefix survives the earlier ones. -/
lemma trial_alive (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM) {j : ℕ} (hj : j ≤ kM)
    {x : Torus3D H.L} (hx : x ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)).act) {k : ℕ}
    (hk : k ≤ j) : x ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act := by
  have hanti : ∀ k < kM, (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω)).act ⊆
      (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act := fun k hk => by
    rcases trial_step_cases h hk with ⟨h1, -, -⟩ | ⟨pre, V, Z, -, -, -, h1, -, -, hF⟩
    · rw [h1]
    · rw [h1]; exact hF.act_sub
  induction j, hk using Nat.le_induction with
  | base => exact hx
  | succ n _ ih => exact ih (by omega) (hanti n (by omega) hx)

/-- **Change of the lag at an unchanged site**, by the change of the inverse. -/
theorem lag_change (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM) {R : ℝ}
    {x : Torus3D H.L} (hs : x ∉ T.slotList) (hR : ∀ z ∈ T.K_0, R ≤ dR x z) {j : ℕ} (hj : j ≤ kM)
    (hx : x ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)).act) :
    ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)).U x -
      (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).U x‖ ≤
        j * (c.C_A * (c.cG * (T.K_0.card * Real.exp (-(c.ν * R))) ^ 2)) := by
  set B := c.C_A * (c.cG * (T.K_0.card * Real.exp (-(c.ν * R))) ^ 2) with hB
  have hB0 : 0 ≤ B := by have := c.C_A_nn; have := c.cG_nn; positivity
  have he : ∀ Z ⊆ T.K_0, expSum c.ν Z x ≤ T.K_0.card * Real.exp (-(c.ν * R)) := fun Z hZ => by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hZ fun _ _ _ => (Real.exp_pos _).le).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun z hz => ?_).trans (nsmul_eq_mul _ _).le
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hR z hz) c.ν_pos.le))
  induction j with
  | zero => simp
  | succ j ih =>
    have hxj := trial_alive h hj hx (Nat.le_succ j)
    have h1 := ih (by omega) hxj
    have h2 : ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)).U x -
        (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)).U x‖ ≤ B := by
      have hc : MassState.CoreEq ((ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)).site x)
          ((ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)).site x) := by
        change MassState.CoreEq ((runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω).curSt.site x)
          ((runTileFreeM T st0 mass0 σ₀ A_pass j ω).curSt.site x)
        rw [trial_site h hj hs hx, trial_site h (by omega) hs hxj]
        exact MassState.CoreEq.refl _
      have hact : ∀ k, (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act =
          (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSet := fun k => ofAcc_act _ _ _
      have hm : (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)).mass x =
          (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)).mass x := by
        have g : ∀ k ≤ kM, x ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act →
            (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).mass x = mass0 x := fun k hk hxk => by
          rw [hact] at hxk
          rw [exec_mass, ite_eq_left hxk]
          exact ((slotInv_run h.slot_one h.two (hk.trans h.le) (h.no_alarm k hk)).other x hs hxk).2
        rw [g _ hj hx, g _ (by omega) hxj]
      have hco := (h.coord j (by omega) x hxj).1
      rcases trial_step_cases h (show j < kM by omega) with ⟨g1, -, -⟩ | ⟨pre, V, Z, gZ, -, -, g1, -, -, hF⟩
      · rw [g1, sub_self, norm_zero]; exact hB0
      · rw [g1] at hc hm hx ⊢
        have hA : (ofExec T pre).A x = (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)).A x := by
          obtain ⟨a1, a2, a3, a4⟩ := hc
          unfold MassState.A; rw [a1, a2, a3, a4, hm, hF.t_eq]
        have e : (ofExec T pre).U x - (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)).U x =
            (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)).A x * ((ofExec T pre).res x x -
              (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)).res x x) := by
          rw [MassState.U_eq, MassState.U_eq, hA, MassState.rho_congr hc]; ring
        rw [e, norm_mul]
        refine mul_le_mul hco ((hF.res_change hxj hxj).trans ?_) (norm_nonneg _) c.C_A_nn
        rw [← pow_two]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (expSum_nonneg _ _ _) (he Z gZ.Z_K0) 2) c.cG_nn
    have h3 := norm_add_le ((ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)).U x -
        (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)).U x)
      ((ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)).U x -
        (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).U x)
    rw [sub_add_sub_cancel] at h3
    push_cast
    linarith

/-- Bound for the change of the rows during a tile.  `u` bounds the change of the lag and `G` the
diagonal of the inverse; the constants of `c`, which may be large, occur in the exponentially small
term only. -/
def rowRho (c : FarConst) (t u G Pm Cr μ R : ℝ) (kM NK : ℕ) : ℝ :=
  Pm * u + 2 * t * ((Cr * G) ^ 2 + (Pm * (c.C_A * G + c.C_ρ)) ^ 2) +
    kM * (Pm ^ 2 * (4 * c.κ ^ 2) * (NK * (Real.exp (-(μ * R)) * (NK * Zsum μ))))

/-- **The rows of the tile weights stay almost constant during a trial**, at every surviving port whose
site is not a slot. -/
theorem tile_row_bound (hL : 3 ≤ H.L) (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM)
    (hKQ : T.K_0 ⊆ T.Q_0) {u G Pm Cr μ R : ℝ} (hμ : 0 < μ) (hν : c.ν = 2 * μ)
    (hR : ∀ x, x ∉ T.Q_0 → ∀ z ∈ T.K_0, R ≤ dR x z)
    (hG : ∀ k ≤ kM, ∀ x ∈ T.Q_0, x ∉ T.slotList →
      x ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act →
        ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).res x x‖ ≤ G)
    (hu : ∀ k ≤ kM, ∀ x ∈ T.Q_0, x ∉ T.slotList →
      x ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act →
      ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).U x -
        (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).U x‖ ≤ u)
    (hP : ∀ k ≤ kM, ∀ x ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act,
      0 ≤ massP (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)) x ∧
        massP (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)) x ≤ Pm)
    (hr : ∀ k ≤ kM, ∀ x ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act,
      0 ≤ ((ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).site x).rExact.im ∧
        ((ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).site x).rExact.im ≤ Cr) :
    ∀ j ≤ kM, ∀ a, 0 < tilePortMass2 T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) a →
      portSite T a ∉ T.slotList →
      |tileRow T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) a -
        tileRow T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω) a| ≤
          rowRho c T.t u G Pm Cr μ R kM T.K_0.card := by
  intro j hj a ha hs
  set run := fun k => runTileFreeM T st0 mass0 σ₀ A_pass k ω with hrun
  set x := portSite T a with hxdef
  have hact : ∀ k, (ofExec T (run k)).act = (run k).curSt.activeSet := fun k => ofAcc_act _ _ _
  have hI : ∀ k ≤ kM, SlotInv T mass0 (run k) := fun k hk =>
    slotInv_run h.slot_one h.two (hk.trans h.le) (h.no_alarm k hk)
  have hxj : x ∈ (ofExec T (run j)).act := by
    rw [hact]
    by_contra hc
    unfold tilePortMass2 at ha
    dsimp only at ha
    rw [ite_eq_left hc] at ha
    exact lt_irrefl _ ha
  have hxk' : ∀ k ≤ j, x ∈ (ofExec T (run k)).act := fun k hk => trial_alive h hj hxj hk
  have hcore : ∀ k ≤ j, ∀ k' ≤ j, MassState.CoreEq ((ofExec T (run k)).site x) ((ofExec T (run k')).site x) :=
    fun k hk k' hk' => by
      change MassState.CoreEq ((run k).curSt.site x) ((run k').curSt.site x)
      rw [trial_site h (hk.trans hj) hs (hxk' k hk), trial_site h (hk'.trans hj) hs (hxk' k' hk')]
      exact MassState.CoreEq.refl _
  have hother : ∀ k ≤ j, x ∉ (run k).remSlots ∧ (run k).portMass x = mass0 x := fun k hk =>
    (hI k (hk.trans hj)).other x hs (hact k ▸ hxk' k hk)
  have hmass : ∀ k ≤ j, (ofExec T (run k)).mass x = mass0 x := fun k hk => by
    rw [exec_mass, ite_eq_left (hact k ▸ hxk' k hk)]; exact (hother k hk).2
  have hm01 : ∀ k ≤ kM, ∀ i ∈ (ofExec T (run k)).act,
      0 ≤ (ofExec T (run k)).mass i ∧ (ofExec T (run k)).mass i ≤ 1 := fun k hk i hi => by
    rcases (hI k hk).twoMass.act i hi with h1 | h1 <;> rw [h1]
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨P.hq0.le, P.hq_lt1.le⟩
  have hunit : ∀ k ≤ kM, IsUnit (ofExec T (run k)).op.det := fun k hk => by
    rw [ofExec_op]; exact Matrix.isUnit_det_of_right_inverse (h.ok k hk).hHG
  have hres : ∀ k ≤ j, ‖(ofExec T (run k)).res x x‖ ≤ G := fun k hk =>
    hG k (hk.trans hj) x (portSite_mem_Q0 T a) hs (hxk' k hk)
  have hwd : ∀ k ≤ j, ‖massWd (ofExec T (run k)) x‖ ≤ c.C_A * G + c.C_ρ := fun k hk => by
    obtain ⟨g1, g2⟩ := h.coord k (hk.trans hj) x (hxk' k hk)
    exact (massWd_le _ x).trans (add_le_add (mul_le_mul g1 (hres k hk) (norm_nonneg _) c.C_A_nn) g2)
  -- the whole row
  have hrow : |rowM (ofExec T (run j)) x - rowM (ofExec T (run 0)) x| ≤
      Pm * u + 2 * T.t * ((Cr * G) ^ 2 + (Pm * (c.C_A * G + c.C_ρ)) ^ 2) := by
    have h0 := hxk' 0 (Nat.zero_le _)
    have hm := hmass 0 (Nat.zero_le _)
    exact rowM_diff hL (hunit 0 (Nat.zero_le _)) (hunit j hj) T.t_pos.le rfl (h.A_ne 0 (Nat.zero_le _))
      (h.A_ne j hj) h0 hxj (hcore j le_rfl 0 (Nat.zero_le _)) ((hmass j le_rfl).trans hm.symm)
      (hm01 0 (Nat.zero_le _) x h0).1 (hm01 0 (Nat.zero_le _) x h0).2
      (hu j hj x (portSite_mem_Q0 T a) hs hxj) (hP 0 (Nat.zero_le _) x h0).1 (hP 0 (Nat.zero_le _) x h0).2
      (hr 0 (Nat.zero_le _) x h0).1 (hr 0 (Nat.zero_le _) x h0).2 (hres 0 (Nat.zero_le _)) (hres j le_rfl)
      (hwd 0 (Nat.zero_le _)) (hwd j le_rfl)
  -- the outer part
  set B := Pm ^ 2 * (4 * c.κ ^ 2) * (T.K_0.card * (Real.exp (-(μ * R)) * (T.K_0.card * Zsum μ))) with hB
  have hB0 : 0 ≤ B := by have := (Zsum_pos hμ).le; positivity
  have hsize : Pm ^ 2 * (4 * c.κ ^ 2) * (expSum c.ν T.K_0 x * ∑ j ∈ T.Q_0ᶜ, expSum c.ν T.K_0 j) ≤ B := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => expSum_nonneg _ _ _)
      (Nat.cast_nonneg _)) (by positivity)
    · unfold expSum
      refine (Finset.sum_le_card_nsmul _ _ 1 fun z _ => ?_).trans (by simp)
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg c.ν_pos.le (dR_nonneg _ _)))
    · rw [hν]; exact sum_out_le hμ hR
  have hout : ∀ k ≤ j, |rowOut T.Q_0 (ofExec T (run k)) x - rowOut T.Q_0 (ofExec T (run 0)) x| ≤ k * B := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : |rowOut T.Q_0 (ofExec T (run (k + 1))) x - rowOut T.Q_0 (ofExec T (run k)) x| ≤ B := by
        have hxs := hxk' (k + 1) hk
        have hcs := hcore (k + 1) hk k (by omega)
        have hms := (hmass (k + 1) hk).trans (hmass k (by omega)).symm
        rcases trial_step_cases h (show k < kM by omega) with ⟨g1, -, -⟩ | ⟨pre, V, Z, gZ, -, -, g1, -, -, hF⟩
        · change ofExec T (run (k + 1)) = ofExec T (run k) at g1
          rw [g1, sub_self, abs_zero]; exact hB0
        · change ofExec T (run (k + 1)) = ofExec T pre at g1
          rw [g1] at hxs hcs hms ⊢
          exact (rowOut_step hF gZ.Z_K0 hKQ hxs hcs hms (hm01 k (by omega)) (hP k (by omega))).trans hsize
      have h3 := abs_add_le (rowOut T.Q_0 (ofExec T (run (k + 1))) x - rowOut T.Q_0 (ofExec T (run k)) x)
        (rowOut T.Q_0 (ofExec T (run k)) x - rowOut T.Q_0 (ofExec T (run 0)) x)
      rw [sub_add_sub_cancel] at h3
      push_cast
      linarith
  have hma : tilePortMass2 T (run j) a = tilePortMass2 T (run 0) a := by
    have g1 := hother j le_rfl
    have g2 := hother 0 (Nat.zero_le _)
    have g3 : portSite T a ∈ (run j).curSt.activeSet := hact j ▸ hxj
    have g4 : portSite T a ∈ (run 0).curSt.activeSet := hact 0 ▸ hxk' 0 (Nat.zero_le _)
    unfold tilePortMass2
    dsimp only
    rw [ite_eq_right (not_not.2 g3), ite_eq_right (not_not.2 g4), ite_eq_right g1.1, ite_eq_right g2.1,
      g1.2, g2.2]
  have hm1 : tilePortMass2 T (run 0) a ≤ 1 := by
    have g2 := hother 0 (Nat.zero_le _)
    have g4 : portSite T a ∈ (run 0).curSt.activeSet := hact 0 ▸ hxk' 0 (Nat.zero_le _)
    unfold tilePortMass2
    dsimp only
    rw [ite_eq_right (not_not.2 g4), ite_eq_right g2.1]
    split_ifs
    · exact zero_le_one
    · rw [g2.2, ← hmass 0 (Nat.zero_le _)]; exact (hm01 0 (Nat.zero_le _) x (hxk' 0 (Nat.zero_le _))).2
  change |tileRow T (run j) a - tileRow T (run 0) a| ≤ _
  rw [tileRow_eq (h.ok j hj) (hI j hj) hxj, tileRow_eq (h.ok 0 (Nat.zero_le _)) (hI 0 (Nat.zero_le _))
    (hxk' 0 (Nat.zero_le _)), hma, ← mul_sub, abs_mul, abs_of_nonneg ((hI 0 (Nat.zero_le _)).mass2_nn a)]
  refine (mul_le_of_le_one_left (abs_nonneg _) hm1).trans ?_
  have h4 := hout j le_rfl
  have h5 : (j : ℝ) * B ≤ kM * B := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) hB0
  have h6 : rowRho c T.t u G Pm Cr μ R kM T.K_0.card =
      Pm * u + 2 * T.t * ((Cr * G) ^ 2 + (Pm * (c.C_A * G + c.C_ρ)) ^ 2) + kM * B := rfl
  rw [h6]
  rw [abs_le] at hrow h4 ⊢
  constructor <;> linarith [hrow.1, hrow.2, h4.1, h4.2]

/-- **The row bound from the records of the trial.**  `cU` bounds the lag records on `Q_test`, `Λ` the
lags at the start; outside `Q_test` the change of the lag is exponentially small. -/
theorem tile_row_bound_rec (hL : 3 ≤ H.L) (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM)
    (hKQ : T.K_0 ⊆ T.Q_0) {η C0 cU Λ μ R R₁ : ℝ} (hμ : 0 < μ) (hν : c.ν = 2 * μ)
    (hR : ∀ x, x ∉ T.Q_0 → ∀ z ∈ T.K_0, R ≤ dR x z)
    (hR₁ : ∀ x, x ∉ T.Q_test → ∀ z ∈ T.K_0, R₁ ≤ dR x z) (hcs : CoordSmall P H η)
    (hent : EntryCoord T η C0 σ₀ (preSiteM T st0 mass0) (preMass st0 mass0))
    (hrec : ∀ k ≤ kM, ∀ i ∈ T.Q_test, ‖(runTileFreeM T st0 mass0 σ₀ A_pass k ω).recU i‖ ≤ cU)
    (hΛ : ∀ x ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).act,
      ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).U x‖ ≤ Λ) {u : ℝ} (hu0 : cU ≤ u)
    (hu1 : kM * (c.C_A * (c.cG * (T.K_0.card * Real.exp (-(c.ν * R₁))) ^ 2)) ≤ u) :
    ∀ j ≤ kM, ∀ a, 0 < tilePortMass2 T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) a →
      portSite T a ∉ T.slotList →
      |tileRow T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) a -
        tileRow T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω) a| ≤
          rowRho c T.t u ((Λ + u + c.C_ρ) / P.c_A) (P.C_r / P.c_A) P.C_r μ R kM T.K_0.card := by
  have hactE : ∀ k, (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act =
      (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSet := fun k => ofAcc_act _ _ _
  have hsite := fun k (hk : k ≤ kM) i
      (hi : i ∈ (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSet) =>
    siteOK_of_stInv hcs hent (runTileFreeM_inv T st0 mass0 σ₀ A_pass ω k (hk.trans h.le)
      (h.no_alarm k hk)) i (Finset.mem_filter.1 hi).2
  have hA : ∀ k ≤ kM, ∀ x ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act,
      P.c_A ≤ ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).A x‖ := fun k hk x hx => by
    rw [hactE] at hx
    have h1 := (hsite k hk x hx).A_lo
    rwa [show (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).A x = _ from ofExec_A hx]
  have hr : ∀ k ≤ kM, ∀ x ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act,
      0 ≤ ((ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).site x).rExact.im ∧
        ((ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).site x).rExact.im ≤ P.C_r :=
    fun k hk x hx => by
      rw [hactE] at hx
      have h1 := hsite k hk x hx
      exact ⟨P.hcr_pos.le.trans h1.r_lo,
        ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans h1.r_hi⟩
  have hu : ∀ k ≤ kM, ∀ x ∈ T.Q_0, x ∉ T.slotList →
      x ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act →
      ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).U x -
        (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).U x‖ ≤ u := by
    intro k hk x _ hs hx
    by_cases hQ : x ∈ T.Q_test
    · have h0 := trial_alive h hk hx (Nat.zero_le k)
      have h1 := (tracked_runTileFreeM T st0 mass0 σ₀ A_pass k ω).U x (hactE k ▸ hx)
      have h2 := hrec k hk x hQ
      rw [h1] at h2
      rw [ofExec_U (h.ok k hk).hHG (hactE k ▸ hx), ofExec_U (h.ok 0 (Nat.zero_le _)).hHG (hactE 0 ▸ h0)]
      exact h2.trans hu0
    · refine (lag_change h hs (hR₁ x hQ) hk hx).trans (le_trans ?_ hu1)
      have := c.C_A_nn; have := c.cG_nn
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (by positivity)
  refine tile_row_bound hL h hKQ hμ hν hR ?_ hu ?_ hr
  · intro k hk x hQ hs hx
    have h0 := trial_alive h hk hx (Nat.zero_le k)
    have h1 : (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).A x *
        (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).res x x =
          (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).U x +
            (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).rho x := by rw [MassState.U_eq]; ring
    have h2 := congrArg norm h1
    rw [norm_mul] at h2
    have h3 := norm_add_le ((ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).U x)
      ((ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).rho x)
    have h4 := norm_sub_norm_le ((ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).U x)
      ((ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).U x)
    have h5 := (h.coord k hk x hx).2
    rw [le_div_iff₀ P.hcA_pos, mul_comm]
    refine (mul_le_mul_of_nonneg_right (hA k hk x hx) (norm_nonneg _)).trans ?_
    linarith [hu k hk x hQ hs hx, hΛ x h0]
  · intro k hk x hx
    obtain ⟨h1, h2⟩ := hr k hk x hx
    exact ⟨div_nonneg h1 (norm_nonneg _), div_le_div₀ (h1.trans h2) h2 P.hcA_pos (hA k hk x hx)⟩

end Run

end Tile

end

end Anderson3D.GapALegalForm
