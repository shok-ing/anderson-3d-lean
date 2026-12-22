import Anderson3D.MsdTileMass
import Anderson3D.MsdGroup
import Anderson3D.MsdLocSweep
import Anderson3D.MsdLocRec
import Anderson3D.AugSweepFreed

/-!
# The drift of the weighted potential in one slot of a tile

Moment proof, steps 4 to 9 for the actual run, in the form which step 11 needs.

* `obsT Q B av β st`: the weighted potential of the box `B` at the state `st`.
* `driftT`: the constant of the drift. It depends on the tile through the clock and the displacements only.
* `TileSm`: the conditions on the constants of a tile, without reference to a state.
* **`slot_sum`**: the sum over the remaining slots and the mean over the outcomes of the change is at most `driftT` times the source.
-/

namespace Anderson3D.Msd

open Finset
open Anderson3D.AugSweep
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPassG
open AndersonTools
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

/-! ### The potential after an outcome is not negative -/

section Abstract

variable {V U : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype U]
variable {S : StepData V V U} {h : Matrix V V ℂ} {h' : V → U → Matrix V V ℂ} {θ θh : V → ℝ} {B : Finset V}
  {b v : V → ℝ} {c : SlotC}

lemma SlotOk.new_nn (H : SlotOk S h h' θ θh B b v c) {x : V} (hx : x ∈ S.X) (u : U) {b' : V → ℝ} (hb0 : ∀ i, 0 ≤ b' i)
    (hb' : ∀ i, b' i ≤ b i - if i = x then θ x else 0) (i j : V) : 0 ≤ pot (newK S h' x u) b' i j := by
  have hF := H.fill_con hx u
  have hN0 : ∀ i l, 0 ≤ newK S h' x u i l := fun i l => by unfold newK; split_ifs <;> positivity
  have hNF : ∀ i l, newK S h' x u i l ≤ fillK S h h' θh x u i l := fun i l => by
    have h1 := H.fill_nn hx u i l
    unfold newK
    split_ifs with hl
    · exact h1
    · unfold fillK; rw [ite_eq_right hl]
  have hNc : Con (newK S h' x u * Matrix.diagonal b') v (c.η / 2) := by
    refine ⟨fun i j => ?_, H.con.v0, hF.η0, fun i => le_trans (sum_le_sum fun j _ => ?_) (hF.le i)⟩
    · rw [Matrix.mul_diagonal]; exact mul_nonneg (hN0 i j) (hb0 j)
    · rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hNF i j) (hb' j) (hb0 j) (H.fill_nn hx u i j)) (H.con.v0 j).le
  exact hNc.pot_nn hN0 i j

end Abstract

section Def

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {E : Type*} [Fintype E]

/-- The weighted potential of a box at a state. -/
def obsT (T : TileConfig P H s l) (Q : CutSys (Torus3D H.L) E) (B : Finset (Torus3D H.L)) (av : Torus3D H.L → ℝ) (β : ℝ)
    (st : TileExecState P H T) : ℝ :=
  wsum Q.tot (pot (boxK B (sqM (rawH T st))) (bT T av β st))

/-- The displacements of a slot, as the data of a slot. -/
def dispD (T : TileConfig P H s l) : StepData (Torus3D H.L) (Torus3D H.L) Unit where
  X := ∅
  Q := cascadeDispBall T ×ˢ cascadeDispBall T
  wt := 0
  c := 0
  θ := 0
  W := fun _ _ => ∅
  Wm := fun _ => ∅

/-- **The constant of the drift of a slot.** -/
def driftT (T : TileConfig P H s l) (C_pre : ℝ) (B_cap : ℕ) (η lo up bm C K₀ K₂ : ℝ) : ℝ :=
  drift₁ (dispD T) (cascadeDispBall T) (tileC T C_pre B_cap η lo up bm) C K₀ K₂
      (fun p => kerK P C_pre / Real.sqrt T.t * okE1 T C_pre p) (okE2 T C_pre) (fun _ => cmx T C_pre * remP T)
      (fun _ _ => (cmx T C_pre ^ 2 + 2 * P.C_A ^ 2) * remP T) +
    drift₂ (dispD T) (tileC T C_pre B_cap η lo up bm) C K₀ K₂ (tileG T C_pre) (fun _ => tileL T C_pre)

/-- The conditions on the constants of a tile, without reference to a state. -/
structure TileSm (T : TileConfig P H s l) (C_pre : ℝ) (B_cap : ℕ) (β ζ η lo up bm : ℝ) : Prop where
  sm : TileStepSmallParams P H T C_pre
  den : 2 * (P.C_A ^ 2 * (kerK P C_pre ^ 2 * T.t)) ≤ 1
  cap : T.B_cap ≤ B_cap
  β0 : 0 ≤ β
  βq : β ≤ P.q
  ζ0 : 0 ≤ ζ
  η0 : 0 < η
  η1 : η ≤ 1 / 2
  num : (1 + ζ) ^ 2 * (1 - β) * (1 + xiT T C_pre) ≤ 1 - η
  lo0 : 0 < lo
  lo1 : lo ≤ min 1 (P.c_r / P.C_A ^ 2)
  up1 : max 1 (P.C_r / P.c_A ^ 2) ≤ up
  bm1 : ((1 + ζ) * P.C_A) ^ 2 ≤ bm
  δ1 : pivD P C_pre * T.t ^ Freedman.aPar ≤ 1 / 2
  small : 2 * (tileC T C_pre B_cap η lo up bm).κP * (tileC T C_pre B_cap η lo up bm).εJ ≤ 1

end Def

section Slot

variable [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {st0 : GlobalStageState H.L} {initSign : Torus3D H.L → Bool} {A_pass C_pre : ℝ} {k : ℕ} {hk : k < T.numSlots}
  {ω : TileOmega P H T} {E : Type*} [Fintype E]

variable (hns : (slotSt T st0 initSign A_pass k ω).stopped = false)
  (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (slotSt T st0 initSign A_pass k ω))
  {B_cap : ℕ} {β ζ η lo up bm : ℝ} (hT : TileSm T C_pre B_cap β ζ η lo up bm)
  {B : Finset (Torus3D H.L)} (hB : ∀ x ∈ (slotSt T st0 initSign A_pass k ω).remSlots, ∀ q ∈ cascadeDispBall T, x + q ∈ B)
  {av : Torus3D H.L → ℝ} (hav : AvOk T av ζ (slotSt T st0 initSign A_pass k ω))
include hns hpre hT hB hav

/-- The contraction in the box, and the hypotheses of the slot. -/
lemma run_slotOk {ix : Torus3D H.L → Fin (T.numSlots - k)} (hix : ∀ idx, ix (pivX hns hk idx) = idx) :
    SlotOk (slotD T st0 initSign A_pass k hk ω ix) (maskM B (rawH T (slotSt T st0 initSign A_pass k ω)))
      (slotK T st0 initSign A_pass k hk ω B ix) (thT T (slotSt T st0 initSign A_pass k ω))
      (thC T (slotSt T st0 initSign A_pass k ω)) B (bT T av β (slotSt T st0 initSign A_pass k ω))
      (vT T (slotSt T st0 initSign A_pass k ω)) (tileC T C_pre B_cap η lo up bm) := by
  have hb := fun i => bT_bd hpre hT.β0 hT.βq hT.ζ0 hav i
  have hbm : 0 ≤ bm := (sq_nonneg _).trans hT.bm1
  refine tile_slotOk hns hpre hT.sm hT.den hix hB hT.cap (fun i => (hb i).1) (fun i => (hb i).2.trans hT.bm1) hbm
    (fun x hx hr => (bT_theta hpre hT.βq hav hx hr).2) ?_ hT.η1 hT.lo0
    (le_trans (zero_le_one.trans (le_max_left _ _)) hT.up1) (fun i => hT.lo1.trans (vT_bd hpre i).1)
    (fun i => (vT_bd hpre i).2.trans hT.up1) hT.δ1 hT.small
  rw [sqM_mask]
  exact (tile_con hpre hT.β0 hT.βq hT.ζ0 hav hT.η0 hT.num).box (fun i j => sqM_nn _ _) (fun i => (hb i).1) B

variable {R C D K₂ : ℝ} {p : ℕ} {Q : CutSys (Torus3D H.L) E}

/-- **The drift of a slot of the actual run.** `χ` is any set of outcomes on which the run goes on. -/
theorem slot_sum (hR : 0 < R) (hQ : Q.Ok (rhoW (dT H.L) R (p + 1)) C) (hC : 2 ^ (p + 1) ≤ C)
    (hρ : Cuts (rhoW (dT H.L) R (p + 1)) C)
    (hnear : ∀ x, ∀ q ∈ cascadeDispBall T, ∀ q' ∈ cascadeDispBall T, rhoW (dT H.L) R (p + 1) (x + q) (x + q') ≤ C)
    (hK₂ : kerK P C_pre ≤ K₂) (hK₂1 : 1 ≤ K₂)
    (hD : (B.card : ℝ) + wsum (rhoW (dT H.L) R (p + 1)) (boxK B (sqM (rawH T (slotSt T st0 initSign A_pass k ω)))) ≤ D)
    (χ : Fin (T.numSlots - k) → Bool × Rest T st0 initSign A_pass k hk ω → Prop) [∀ i q, Decidable (χ i q)]
    (hχ : ∀ i q, χ i q → (postSt T st0 initSign A_pass k hk ω i q).stopped = false) :
    ∑ idx, ∑ q, outW T st0 initSign A_pass k hk ω q *
        ((if χ idx q then obsT T Q B av β (postSt T st0 initSign A_pass k hk ω idx q) else 0) -
          obsT T Q B av β (slotSt T st0 initSign A_pass k ω)) ≤
      driftT T C_pre B_cap η lo up bm C (lamC (up / lo) η (kerK P C_pre) bm (p + 1)) K₂ * D := by
  classical
  have hd : Met (dT H.L) := dT_met
  obtain ⟨ix, hix⟩ := exists_ix hns hk
  have hOk := run_slotOk hns hpre hT hB hav hix (hk := hk)
  set st := slotSt T st0 initSign A_pass k ω with hst
  set S := slotD T st0 initSign A_pass k hk ω ix with hS
  have hK := kerK_pos hpre
  have hb := fun i => bT_bd hpre hT.β0 hT.βq hT.ζ0 hav i
  have hbm : 0 ≤ bm := (sq_nonneg _).trans hT.bm1
  have hker := (rawH_ker hpre).mask B
  have hD0 : 0 ≤ D := le_trans (add_nonneg (Nat.cast_nonneg _) (wsum_nn
    (fun i j => add_nonneg zero_le_one (pow_nonneg (div_nonneg (hd.nn i j) hR.le) _)) (boxK_nn fun i j => sqM_nn _ _))) hD
  have hw := rhoW_ok hd hR (Nat.le_add_left 1 p) hC hD0
  have htot : ∀ i j, 0 ≤ Q.tot i j := fun i j => sum_nonneg fun e _ => mul_nonneg (hQ.w0 e) (mul_nonneg (hQ.φ0 e i) (hQ.ψ0 e j))
  have hdisp : DispOk S (cascadeDispBall T) (rhoW (dT H.L) R (p + 1)) C := tile_dispOk hns hpre hnear
  have hmean := tile_meanOk hns hpre hT.sm hT.den (hk := hk) (ix := ix)
  have hsec := tile_secOk hns hpre hT.sm (hk := hk) (ix := ix)
  have hsy : (sqM (maskM B (rawH T st)))ᵀ = sqM (maskM B (rawH T st)) := hOk.Msymm
  have hloup : lo ≤ up := hT.lo1.trans ((min_le_left _ _).trans ((le_max_left _ _).trans hT.up1))
  have hrow : ∀ i, ∑ j, sqM (maskM B (rawH T st)) i j ≤ kerK P C_pre := fun i => hker.row i
  have hD' : (B.card : ℝ) + ∑ i, ∑ j, rhoW (dT H.L) R (p + 1) i j * sqM (maskM B (rawH T st)) i j ≤ D := by
    rw [sqM_mask]; exact hD
  have hΛ := boxM_cls (B := B) hd hR hOk.con hOk.η1 hOk.lo0 hOk.vlo hOk.vup hsy (fun i j => sqM_nn _ _) hOk.b0 hOk.ble hbm hrow hK.le hloup p hD'
  have hM : Cls (rhoW (dT H.L) R (p + 1)) D K₂ (sqM (maskM B (rawH T st))) := by
    refine ⟨zero_le_one.trans hK₂1, fun i j => sqM_nn _ _, fun i => (hrow i).trans hK₂, fun j => ?_, ?_⟩
    · refine (le_of_eq (sum_congr rfl fun i _ => ?_)).trans ((hrow j).trans hK₂)
      exact congrFun (congrFun hsy j) i
    · have h1 : ∑ i, ∑ j, rhoW (dT H.L) R (p + 1) i j * sqM (maskM B (rawH T st)) i j ≤ D := by
        linarith [(Nat.cast_nonneg B.card : (0 : ℝ) ≤ _)]
      exact h1.trans (le_mul_of_one_le_left hD0 hK₂1)
  -- the diagonal after an outcome
  set b' : Torus3D H.L → Bool × Rest T st0 initSign A_pass k hk ω → Torus3D H.L → ℝ := fun x u =>
    if χ (ix x) u then bT T av β (postSt T st0 initSign A_pass k hk ω (ix x) u) else
      fun i => bT T av β st i - if i = x then thT T st x else 0 with hb'
  have hbb : ∀ x ∈ S.X, ∀ u i, 0 ≤ b' x u i ∧ b' x u i ≤ bT T av β st i - if i = x then thT T st x else 0 := by
    intro x hx u i
    obtain ⟨hxa, hxr⟩ := mem_filter.1 hx
    have e := pivX_ix hns hix hxr
    rw [hb']; dsimp only
    by_cases hc : χ (ix x) u
    · rw [ite_eq_left hc]
      have h1 := post_bT hns hpre hT.β0 hT.βq hT.ζ0 hav (ix x) u (hχ _ _ hc) (by rw [e]; exact hxa) i
      rw [e] at h1
      exact h1
    · rw [ite_eq_right hc]
      refine ⟨?_, le_rfl⟩
      split_ifs with hix'
      · rw [hix']; linarith [(bT_theta hpre hT.βq hav hxa hxr).2]
      · rw [sub_zero]; exact (hb i).1
  have key := slot_drift (b' := b') hOk hQ hw hρ hΛ hM hdisp hmean hsec outW_sum.le hK (fun x hx u i => (hbb x hx u i).1)
    fun x hx u i => (hbb x hx u i).2
  -- the kernel after an outcome
  have hnew : ∀ x ∈ S.X, ∀ u, newK S (slotK T st0 initSign A_pass k hk ω B ix) x u =
      boxK B (sqM (rawH T (postSt T st0 initSign A_pass k hk ω (ix x) u))) := by
    intro x hx u
    have e := pivX_ix hns hix (mem_filter.1 hx).2
    ext i j
    rw [← sqM_mask]
    unfold newK
    split_ifs with hl
    · have h1 := post_lost hns hpre hT.sm (ix x) u (i := i) (j := j) (by rw [e]; exact hl)
      unfold sqM maskM
      rw [h1, ite_self, norm_zero, zero_pow two_ne_zero]
    · rfl
  -- one site
  have hsite : ∀ x ∈ S.X, ∑ q, outW T st0 initSign A_pass k hk ω q *
      ((if χ (ix x) q then obsT T Q B av β (postSt T st0 initSign A_pass k hk ω (ix x) q) else 0) - obsT T Q B av β st) ≤
      ∑ u, S.wt u * (∑ i, ∑ j, Q.tot i j * pot (newK S (slotK T st0 initSign A_pass k hk ω B ix) x u) (b' x u) i j -
        ∑ i, ∑ j, Q.tot i j * pot (sqM (maskM B (rawH T st))) (bT T av β st) i j) := by
    intro x hx
    refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (outW_nonneg u)
    rw [sqM_mask]
    refine sub_le_sub_right ?_ _
    by_cases hc : χ (ix x) u
    · rw [ite_eq_left hc, hnew x hx u]
      have e : b' x u = bT T av β (postSt T st0 initSign A_pass k hk ω (ix x) u) := by rw [hb']; exact ite_eq_left hc
      rw [e]
      exact le_rfl
    · rw [ite_eq_right hc]
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (htot i j)
        (hOk.new_nn hx u (fun i => (hbb x hx u i).1) (fun i => (hbb x hx u i).2) i j)
  have hobs0 : 0 ≤ obsT T Q B av β st := by
    have h1 : ∀ i j, 0 ≤ pot (sqM (maskM B (rawH T st))) (bT T av β st) i j := hOk.con.pot_nn fun i j => sqM_nn _ _
    rw [sqM_mask] at h1
    exact wsum_nn htot h1
  -- the sum over the remaining slots
  have hle : ∀ idx, ∑ q, outW T st0 initSign A_pass k hk ω q *
      ((if χ idx q then obsT T Q B av β (postSt T st0 initSign A_pass k hk ω idx q) else 0) - obsT T Q B av β st) ≤
      if pivX hns hk idx ∈ st.curSt.activeSet then ∑ q, outW T st0 initSign A_pass k hk ω q *
        ((if χ idx q then obsT T Q B av β (postSt T st0 initSign A_pass k hk ω idx q) else 0) - obsT T Q B av β st) else 0 := by
    intro idx
    split_ifs with hx
    · exact le_rfl
    · refine sum_nonpos fun q _ => mul_nonpos_of_nonneg_of_nonpos (outW_nonneg q) ?_
      by_cases hc : χ idx q
      · rw [ite_eq_left hc]
        obtain ⟨e1, e2⟩ := post_term hns av β idx q (hχ _ _ hc) hx
        unfold obsT
        rw [e1, e2, sub_self]
      · rw [ite_eq_right hc]; linarith
  refine (sum_le_sum fun idx _ => hle idx).trans ?_
  rw [sum_slots hns hix fun x idx => ∑ q, outW T st0 initSign A_pass k hk ω q *
    ((if χ idx q then obsT T Q B av β (postSt T st0 initSign A_pass k hk ω idx q) else 0) - obsT T Q B av β st)]
  exact (sum_le_sum hsite).trans key

end Slot

end

end Anderson3D.Msd
