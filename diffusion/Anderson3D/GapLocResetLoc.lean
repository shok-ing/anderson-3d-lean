import Anderson3D.GapLocReset
import Anderson3D.GapLocRun

/-!
# Stored reset, part 4: the concrete data of both resets

* `resetBall`, `resetK`, `resetCuts`: boxes of radius `⌈t⁻⁴⌉`, number of levels and the energy cuts of
  the stored value at `y`: the cuts of all boxes with centres in the range of the iteration.
* `recEnv`: the state built from stored records.
* `resetLoc`, `resetLocOK`: the `ResetLoc` of `GapLocRun`; it reads only the ball `resetNb`.
* `resetNb_reach`: the ball has radius at most `t⁻⁵`.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.GapALegal Anderson3D.GapCRow
open AndersonTools

noncomputable section

variable {L : ℕ} [NeZero L]

/-- `L¹` ball. -/
def l1B (x : Torus3D L) (R : ℕ) : Finset (Torus3D L) := Finset.univ.filter fun v => torusL1Dist L x v ≤ R

lemma mem_l1B {x v : Torus3D L} {R : ℕ} : v ∈ l1B x R ↔ torusL1Dist L x v ≤ R := by simp [l1B]

lemma self_mem_l1B (x : Torus3D L) (R : ℕ) : x ∈ l1B x R := by
  rw [mem_l1B, torusL1Dist_self]; exact Nat.zero_le _

lemma l1B_trans {x y v : Torus3D L} {R R' : ℕ} (h : x ∈ l1B y R) (h' : v ∈ l1B x R') :
    v ∈ l1B y (R + R') := by
  rw [mem_l1B] at *
  exact (torusL1Dist_triangle L y x v).trans (add_le_add h h')

lemma l1B_mono {x : Torus3D L} {R R' : ℕ} (h : R ≤ R') : l1B x R ⊆ l1B x R' := fun v hv => by
  rw [mem_l1B] at *; exact hv.trans h

/-- Box of a site. -/
def resetBall (t : ℝ) (x : Torus3D L) : Finset (Torus3D L) := l1B x (resetRad t)

/-- Number of levels. -/
def resetK (c_r t : ℝ) : ℕ := ⌈6 / (t * (c_r / 2)) / t ^ (6000 : ℕ)⌉₊

/-- Stored diagonal. -/
def storedDiag (st : GlobalStageState L) : Torus3D L → ℂ :=
  (withR st fun i => (st.site i).rStored).physDiag

/-- Energy cuts of the box of `x`. -/
def oneCuts (kf : Factor) (c_r : ℝ) (st : GlobalStageState L) (x : Torus3D L) : Finset ℝ :=
  boxCuts kf (trimBox (resetBall st.t x) st) st.activeSet (storedDiag st) (resetK c_r st.t) (st.t ^ (6000 : ℕ))

/-- Energy cuts of the stored value at `y`. -/
def resetCuts (kf : Factor) (C₁ c_r : ℝ) (st : GlobalStageState L) (y : Torus3D L) : Finset ℝ :=
  (l1B y (resetDepth C₁ st.t * resetRad st.t)).biUnion (oneCuts kf c_r st)

/-! ## Congruence in the records -/

lemma trimBox_congr {B : Finset (Torus3D L)} {st st' : GlobalStageState L}
    (h : ∀ v ∈ B, st.site v = st'.site v) : trimBox B st = trimBox B st' := by
  have h1 : st.terminalSet ∩ B = st'.terminalSet ∩ B := by
    ext v
    simp only [GlobalStageState.terminalSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, b⟩; exact ⟨h v b ▸ a, b⟩
    · rintro ⟨a, b⟩; exact ⟨(h v b).symm ▸ a, b⟩
  unfold trimBox; rw [h1]

lemma diag_congr {st st' : GlobalStageState L} (ht : st.t = st'.t) {r r' : Torus3D L → ℂ} {v : Torus3D L}
    (h : st.site v = st'.site v) (hr : r v = r' v) : (withR st r).physDiag v = (withR st' r').physDiag v := by
  unfold GlobalStageState.physDiag withR; dsimp only; rw [h, hr, ht]

lemma cutMat_congr {Q : Finset (Torus3D L)} {y y' : Torus3D L → ℂ} (E : ℝ) (h : ∀ v ∈ Q, y v = y' v) :
    cutSchrodingerMat L Q y E = cutSchrodingerMat L Q y' E := by
  ext i j; unfold cutSchrodingerMat; rw [h i.1 i.2]

lemma resetBoxMap_env (hL : 3 ≤ L) (B : Torus3D L → Finset (Torus3D L)) {st st' : GlobalStageState L}
    (ht : st.t = st'.t) (hE : st.E = st'.E) (r : Torus3D L → ℂ) {x : Torus3D L} (hx : x ∈ B x)
    (h : ∀ v ∈ B x, st.site v = st'.site v) : resetBoxMap B st r x = resetBoxMap B st' r x := by
  have hG : boxRes (B x) st.t (withR st r) (fun _ => 1) = boxRes (B x) st'.t (withR st' r) (fun _ => 1) := by
    rw [boxRes_withR hL, boxRes_withR hL, trimBox_congr h, hE]
    have hm := cutMat_congr (Q := trimBox (B x) st') st'.E
      (y := (withR st r).physDiag) (y' := (withR st' r).physDiag)
      fun v hv => diag_congr ht (h v (trimBox_sub _ _ hv)) rfl
    funext i j; unfold cutExt; rw [hm]
  rw [resetBoxMap_eq, resetBoxMap_eq, hG, h x hx, ht]

lemma storedDiag_congr {st st' : GlobalStageState L} (ht : st.t = st'.t) {v : Torus3D L}
    (h : st.site v = st'.site v) : storedDiag st v = storedDiag st' v :=
  diag_congr ht h (congrArg SiteData.rStored h)

lemma boxCuts_congr {kf : Factor} {Q A A' : Finset (Torus3D L)} {y y' : Torus3D L → ℂ} (K : ℕ) (δ : ℝ)
    (hA : ∀ v ∈ Q, v ∈ A ↔ v ∈ A') (hy : ∀ v ∈ Q, y v = y' v) :
    boxCuts kf Q A y K δ = boxCuts kf Q A' y' K δ := by
  have hf : (Finset.univ.filter fun i : {x // x ∈ Q} => i.1 ∈ A) =
      Finset.univ.filter fun i : {x // x ∈ Q} => i.1 ∈ A' :=
    Finset.filter_congr fun i _ => hA i.1 i.2
  unfold boxCuts
  rw [cutMat_congr 0 hy, hf]

lemma oneCuts_congr {kf : Factor} {c_r : ℝ} {st st' : GlobalStageState L} (ht : st.t = st'.t) {x : Torus3D L}
    (h : ∀ v ∈ resetBall st.t x, st.site v = st'.site v) : oneCuts kf c_r st x = oneCuts kf c_r st' x := by
  unfold oneCuts
  rw [trimBox_congr h, ← ht]
  exact boxCuts_congr _ _
    (fun v hv => by rw [mem_active_iff, mem_active_iff, h v (trimBox_sub _ _ hv)])
    fun v hv => storedDiag_congr ht (h v (trimBox_sub _ _ hv))

lemma resetCuts_congr {kf : Factor} {C₁ c_r : ℝ} {st st' : GlobalStageState L} (ht : st.t = st'.t) (y : Torus3D L)
    (h : ∀ v ∈ l1B y ((resetDepth C₁ st.t + 1) * resetRad st.t), st.site v = st'.site v) :
    resetCuts kf C₁ c_r st y = resetCuts kf C₁ c_r st' y := by
  unfold resetCuts
  rw [← ht]
  refine Finset.biUnion_congr rfl fun x hx => oneCuts_congr ht fun v hv => h v ?_
  have := l1B_trans hx hv
  rwa [← Nat.succ_mul] at this

/-- The iterate at `y` reads the records of its ball. -/
theorem storedReset_congr (hL : 3 ≤ L) {st st' : GlobalStageState L} (ht : st.t = st'.t) (hE : st.E = st'.E)
    (M : ℕ) (y : Torus3D L) (h : ∀ v ∈ l1B y ((M + 1) * resetRad st.t), st.site v = st'.site v) :
    storedReset (resetBall st.t) M st y = storedReset (resetBall st.t) M st' y := by
  have key : ∀ k ≤ M, ∀ x ∈ l1B y ((M - k) * resetRad st.t),
      (resetBoxMap (resetBall st.t) st)^[k] (fun i => (st.site i).rStored) x =
        (resetBoxMap (resetBall st.t) st')^[k] (fun i => (st'.site i).rStored) x := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      have := h x (l1B_mono (Nat.mul_le_mul_right _ (by omega)) hx)
      change (st.site x).rStored = (st'.site x).rStored
      rw [this]
    | succ k ih =>
      intro hk x hx
      have hxb : ∀ v ∈ resetBall st.t x, v ∈ l1B y ((M - k) * resetRad st.t) := fun v hv => by
        have := l1B_trans hx hv
        rwa [← Nat.succ_mul, show (M - (k + 1)).succ = M - k by omega] at this
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        resetBoxMap_env hL (resetBall st.t) ht hE _ (self_mem_l1B x _) fun v hv =>
          h v (l1B_mono (Nat.mul_le_mul_right _ (by omega)) (hxb v hv))]
      exact resetBoxMap_congr hL _ st' (ih (by omega) x (hxb x (self_mem_l1B x _)))
        fun v hv => ih (by omega) v (hxb v hv)
  have h0 : y ∈ l1B y ((M - M) * resetRad st.t) := self_mem_l1B y _
  exact key M le_rfl y h0

/-! ## The `ResetLoc` -/

/-- State built from stored records. -/
def recEnv (t e : ℝ) (r : Torus3D L → SRec) : GlobalStageState L :=
  ⟨0, t, 0, e, fun i => (r i).site⟩

/-- Neighbourhood read by the stored value at `y`. -/
def resetNb (C₁ t : ℝ) (y : Torus3D L) : Finset (Torus3D L) := l1B y ((resetDepth C₁ t + 1) * resetRad t)

/-- **The concrete stored reset at clock `t`.** -/
def resetLoc (L : ℕ) [NeZero L] (kf : Factor) (C₁ c_r t : ℝ) : ResetLoc (Torus3D L) where
  Nb := resetNb C₁ t
  sub y r _ := resetCuts kf C₁ c_r (recEnv t 0 r) y
  val y r e := storedReset (resetBall t) (resetDepth C₁ t) (recEnv t e r) y

theorem resetLocOK (hL : 3 ≤ L) (kf : Factor) (C₁ c_r t : ℝ) : ResetLocOK (resetLoc L kf C₁ c_r t) where
  self x := self_mem_l1B x _
  sub y r r' h := by
    funext _
    exact resetCuts_congr (st := recEnv t 0 r) (st' := recEnv t 0 r') rfl y
      fun v hv => congrArg SRec.site (h v hv)
  val y r r' h := by
    funext e
    exact storedReset_congr hL (st := recEnv t e r) (st' := recEnv t e r') rfl rfl _ y
      fun v hv => congrArg SRec.site (h v hv)

/-- **Range of a stored reset.** -/
theorem resetNb_reach (C₁ : ℝ) (hC₁ : 0 < C₁) : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 4 ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
    (((resetDepth C₁ t + 1) * resetRad t : ℕ) : ℝ) ≤ (t⁻¹) ^ 5 := by
  obtain ⟨A, hA⟩ : ∃ A, A = 8001 * (C₁ + 1) + 1 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  refine ⟨min (1 / 4) ((1 / (A * 64)) ^ 2), by positivity, min_le_left _ _, fun t ht htt => ?_⟩
  obtain ⟨h4, hDt⟩ := le_min_iff.1 htt
  have hst : Real.sqrt t ≤ 1 / (A * 64) := Real.sqrt_le_iff.2 ⟨by positivity, hDt⟩
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hℓ1 : 1 ≤ Real.log (2 / t) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h8 : 8 ≤ 2 / t := by rw [le_div_iff₀ ht]; linarith
    linarith [Real.exp_one_lt_d9]
  have hℓ : Real.log (2 / t) ^ 2 ≤ 32 / Real.sqrt t := by
    have h1 := Real.log_le_rpow_div (x := 2 / t) (by positivity) (show (0 : ℝ) < 1 / 4 by norm_num)
    have h2 : ((2 / t) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (2 / t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]; norm_num
    have h3 : Real.sqrt (2 / t) ≤ 2 / Real.sqrt t := by
      rw [Real.sqrt_div (by norm_num)]
      exact div_le_div_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) hs0.le
    calc Real.log (2 / t) ^ 2 ≤ ((2 / t) ^ (1 / 4 : ℝ) / (1 / 4)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
      _ = 16 * Real.sqrt (2 / t) := by rw [div_pow, h2]; ring
      _ ≤ 16 * (2 / Real.sqrt t) := by linarith
      _ = _ := by ring
  have hM : ((resetDepth C₁ t : ℕ) : ℝ) + 1 ≤ A * Real.log (2 / t) ^ 2 := by
    unfold resetDepth
    push_cast
    generalize Real.log (2 / t) = ℓ at hℓ1
    have h1 : ((⌈8000 * ℓ⌉₊ : ℕ) : ℝ) ≤ 8001 * ℓ := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 8000 * ℓ by linarith)]
    have h2 : ((⌈C₁ * ℓ⌉₊ : ℕ) : ℝ) ≤ (C₁ + 1) * ℓ := by
      have := Nat.ceil_lt_add_one (show 0 ≤ C₁ * ℓ by positivity)
      linarith
    have h3 := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
    rw [hA]; nlinarith
  have hn : (resetRad t : ℝ) ≤ 2 * (t⁻¹) ^ 4 := by
    have h1 : (resetRad t : ℝ) ≤ (t⁻¹) ^ 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 1 ≤ (t⁻¹) ^ 4 := one_le_pow₀ ((one_le_inv₀ ht).2 (by linarith))
    linarith
  have hfin : A * (32 / Real.sqrt t) * 2 ≤ t⁻¹ := by
    have h1 : A * 64 * Real.sqrt t ≤ 1 := by
      have := (le_div_iff₀ (by positivity : 0 < A * 64)).1 hst
      linarith
    rw [show A * (32 / Real.sqrt t) * 2 = A * 64 / Real.sqrt t by ring, div_le_iff₀ hs0,
      inv_mul_eq_div, le_div_iff₀ ht]
    calc A * 64 * t = A * 64 * Real.sqrt t * Real.sqrt t := by rw [mul_assoc (A * 64), hss]
      _ ≤ 1 * Real.sqrt t := mul_le_mul_of_nonneg_right h1 hs0.le
      _ = _ := one_mul _
  rw [Nat.cast_mul, Nat.cast_add_one]
  calc ((resetDepth C₁ t : ℕ) + 1 : ℝ) * resetRad t ≤ A * Real.log (2 / t) ^ 2 * (2 * (t⁻¹) ^ 4) :=
        mul_le_mul hM hn (Nat.cast_nonneg _) (by positivity)
    _ ≤ A * (32 / Real.sqrt t) * (2 * (t⁻¹) ^ 4) := by gcongr
    _ = A * (32 / Real.sqrt t) * 2 * (t⁻¹) ^ 4 := by ring
    _ ≤ t⁻¹ * (t⁻¹) ^ 4 := by gcongr
    _ = _ := by ring

end

end Anderson3D.GapLoc
