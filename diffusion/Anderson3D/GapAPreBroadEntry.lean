import Anderson3D.GapAPreBroad
import Anderson3D.GapAPreSharp

/-!
# Part A, prefix legality: the two broad comparisons at a tile state from the global port form

The ports of the tile are part of the global ports. A potential on them is extended by the lattice
function `v` at the other sites, so that its global split energy is at most the local energy `tEnergy`
(`broadN_of_global`). The local Gram matrix dominates the square norm, so the choice `v = 0` gives
the comparison with it (`broadG_of_broadN`).
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.GapALegalForm Anderson3D.GapAJoin Anderson3D.GapAL
open AndersonTools TrialUpdates

noncomputable section

lemma sum_dite {X : Type*} [Fintype X] [DecidableEq X] {M : Type*} [AddCommMonoid M] (A : Finset X)
    (F : {i // i ∈ A} → M) : ∑ i, F i = ∑ x, if h : x ∈ A then F ⟨x, h⟩ else 0 := by
  rw [← Finset.sum_subset (Finset.subset_univ A) fun x _ hx => dite_eq_right hx, ← Finset.sum_coe_sort A]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- Quadratic forms of two weighted point families, one dominated by the other. -/
lemma dominated_form {X ι κ : Type*} [Fintype ι] [Fintype κ] {π : ι → X} {σ : κ → X} {ν : ι → ℝ}
    {μ : κ → ℝ} {f : ι → ℂ} {F : κ → ℂ} (hν : ∀ a, 0 ≤ ν a)
    (h : ∀ Φ : X → ℂ → ℝ, (∀ x c, 0 ≤ Φ x c) → ∑ a, ν a * Φ (π a) (f a) ≤ ∑ p, μ p * Φ (σ p) (F p))
    (k : X → X → ℝ) (hk : ∀ x y, 0 ≤ k x y) (hμ : ∀ p, 0 ≤ μ p) :
    ∑ a, ∑ b, ν a * ν b * k (π a) (π b) * ‖f a - f b‖ ^ 2 ≤
      ∑ p, ∑ p', μ p * μ p' * k (σ p) (σ p') * ‖F p - F p'‖ ^ 2 := by
  have h1 : ∀ x c, ∑ b, ν b * (k x (π b) * ‖c - f b‖ ^ 2) ≤ ∑ p', μ p' * (k x (σ p') * ‖c - F p'‖ ^ 2) :=
    fun x c => h (fun y d => k x y * ‖c - d‖ ^ 2) fun y d => mul_nonneg (hk x y) (sq_nonneg _)
  calc _ = ∑ a, ν a * ∑ b, ν b * (k (π a) (π b) * ‖f a - f b‖ ^ 2) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    _ ≤ ∑ a, ν a * ∑ p', μ p' * (k (π a) (σ p') * ‖f a - F p'‖ ^ 2) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h1 _ _) (hν a)
    _ ≤ ∑ p, μ p * ∑ p', μ p' * (k (σ p) (σ p') * ‖F p - F p'‖ ^ 2) :=
        h (fun x c => ∑ p', μ p' * (k x (σ p') * ‖c - F p'‖ ^ 2)) fun x c =>
          Finset.sum_nonneg fun p' _ => mul_nonneg (hμ p') (mul_nonneg (hk _ _) (sq_nonneg _))
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p' _ => by ring

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {A₀ : Finset (Torus3D H.L)} {st : TileExecState P H T}

/-- The reserve port of a site of the tile. -/
def resP (T : TileConfig P H s l) (x : {x // x ∈ T.Q_0}) : PortIdx T := finSumFinEquiv (.inl (T.Q_0.equivFin x))
/-- The bit port of a site of the tile. -/
def bitP (T : TileConfig P H s l) (x : {x // x ∈ T.Q_0}) : PortIdx T := finSumFinEquiv (.inr (T.Q_0.equivFin x))

@[simp] lemma site_resP (x : {x // x ∈ T.Q_0}) : portSite T (resP T x) = x.1 := by simp [portSite, resP]
@[simp] lemma site_bitP (x : {x // x ∈ T.Q_0}) : portSite T (bitP T x) = x.1 := by
  rw [portSite, bitP, Equiv.symm_apply_apply]; simp
@[simp] lemma bit_resP (x : {x // x ∈ T.Q_0}) : portIsBit T (resP T x) = false := by simp [portIsBit, resP]
@[simp] lemma bit_bitP (x : {x // x ∈ T.Q_0}) : portIsBit T (bitP T x) = true := by
  rw [portIsBit, bitP, Equiv.symm_apply_apply]; rfl

lemma sum_ports (h : PortIdx T → ℝ) :
    ∑ a, h a = ∑ x : {x // x ∈ T.Q_0}, (h (resP T x) + h (bitP T x)) := by
  rw [← Equiv.sum_comp finSumFinEquiv h, Fintype.sum_sum_type, Finset.sum_add_distrib,
    ← Equiv.sum_comp T.Q_0.equivFin, ← Equiv.sum_comp T.Q_0.equivFin fun i => h (finSumFinEquiv (.inr i))]
  rfl

/-- Weights of the tile form. -/
lemma portW_site (hX : ExecOK T st) (hnn : ∀ a, 0 ≤ tilePortMass2 T st a) (a b : PortIdx T) :
    portW T st a b = tilePortMass2 T st a * tilePortMass2 T st b *
      (massP (ofExec T st) (portSite T a) * massP (ofExec T st) (portSite T b) *
        ‖siteK (ofExec T st) (portSite T a) (portSite T b)‖) := by
  by_cases h0 : tilePortMass2 T st a = 0 ∨ tilePortMass2 T st b = 0
  · rw [portW_zero h0]; rcases h0 with h | h <;> rw [h] <;> ring
  · rw [not_or] at h0
    have hact : ∀ c, tilePortMass2 T st c ≠ 0 → portSite T c ∈ st.curSt.activeSet := fun c hc => by
      by_contra h; exact hc (by unfold tilePortMass2; simp [h])
    unfold portW tilePortP TrialUpdates.portP entryF tilePortT TrialUpdates.portT qrt
    dsimp only
    rw [massP_exec (hact a h0.1), massP_exec (hact b h0.2), ← physH_sq hX, norm_pow, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.sqrt_nonneg _)]
    have h1 := Real.mul_self_sqrt (hnn a)
    have h2 := Real.mul_self_sqrt (hnn b)
    calc _ = (Real.sqrt (tilePortMass2 T st a) * Real.sqrt (tilePortMass2 T st a)) *
          (Real.sqrt (tilePortMass2 T st b) * Real.sqrt (tilePortMass2 T st b)) *
          (pSite (st.curSt.site (portSite T a)).rExact (tileSiteA T st (portSite T a)) *
            pSite (st.curSt.site (portSite T b)).rExact (tileSiteA T st (portSite T b)) *
            ‖tilePhysH T st (portSite T a) (portSite T b)‖ ^ 2) := by ring
      _ = _ := by rw [h1, h2]

/-- **`BroadN` from the broad bound of the global port form.** -/
theorem broadN_of_global {C : ℝ} (hX : ExecOK T st) (hsub : st.curSt.activeSet ⊆ A₀) (hC : 0 ≤ C)
    (hone : ∀ x ∈ st.remSlots, x ∈ st.curSt.activeSet → st.portMass x = 1)
    (htwo : ∀ x ∈ st.curSt.activeSet, st.portMass x = 1 ∨ st.portMass x = P.q)
    (hnn : ∀ a, 0 ≤ tilePortMass2 T st a)
    (hpos : ∀ x ∈ st.curSt.activeSet, 0 < massP (ofExec T st) x)
    (hglob : ∀ (F : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ),
      portForm A₀ P.w P.q (ofExec T st) F ≤ C * ((∑ p, portMu P.w P.q p * ‖F p - v (portSiteOf p)‖ ^ 2) +
        (H.clock 0 * T.t)⁻¹ * torusGradNormSq H.L v)) : BroadN T C st := by
  intro f v
  have hw := P.hw_pos
  have hq := P.hq0
  have hwq := P.hwq
  set M := ofExec T st with hM
  have hact : M.act = st.curSt.activeSet := ofAcc_act _ _ _
  have hmass : ∀ x ∈ st.curSt.activeSet, M.mass x = st.portMass x := fun x hx => ite_eq_left hx
  let F : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ := Sum.elim
    (fun i => if h : i.1 ∈ T.Q_0 then
      (if i.1 ∈ st.remSlots then f (bitP T ⟨i.1, h⟩) else f (resP T ⟨i.1, h⟩)) else v i.1)
    (fun i => if h : i.1 ∈ T.Q_0 then f (resP T ⟨i.1, h⟩) else v i.1)
  let μ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℝ := fun p => if p ∈ portAlive A₀ M then portMu P.w P.q p else 0
  have hμ : ∀ p, 0 ≤ μ p := fun p => by
    dsimp only [μ]; split_ifs
    · exact portMu_nn hw.le hq.le p
    · exact le_rfl
  have hinl : ∀ i : {i // i ∈ A₀}, (Sum.inl i : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ∈ portAlive A₀ M ↔
      i.1 ∈ st.curSt.activeSet ∧ st.portMass i.1 = 1 := fun i => by
    rw [mem_portAlive]
    change (i.1 ∈ M.act ∧ M.mass i.1 = 1) ↔ _
    rw [hact]
    exact and_congr_right fun h => by rw [hmass _ h]
  have hinr : ∀ i : {i // i ∈ A₀}, (Sum.inr i : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ∈ portAlive A₀ M ↔
      i.1 ∈ st.curSt.activeSet := fun i => by
    rw [mem_portAlive]
    change i.1 ∈ M.act ↔ _
    rw [hact]
  have hdom : ∀ Φ : Torus3D H.L → ℂ → ℝ, (∀ x c, 0 ≤ Φ x c) →
      ∑ a, tilePortMass2 T st a * Φ (portSite T a) (f a) ≤ ∑ p, μ p * Φ (pS p) (F p) := by
    intro Φ hΦ
    rw [sum_ports, sum_dite, Fintype.sum_sum_type, ← Finset.sum_add_distrib, sum_dite A₀]
    refine Finset.sum_le_sum fun x _ => ?_
    have hr : 0 ≤ if h : x ∈ A₀ then μ (.inl ⟨x, h⟩) * Φ (pS (B := A₀) (.inl ⟨x, h⟩)) (F (.inl ⟨x, h⟩)) +
        μ (.inr ⟨x, h⟩) * Φ (pS (B := A₀) (.inr ⟨x, h⟩)) (F (.inr ⟨x, h⟩)) else 0 := by
      split_ifs
      · exact add_nonneg (mul_nonneg (hμ _) (hΦ _ _)) (mul_nonneg (hμ _) (hΦ _ _))
      · exact le_rfl
    by_cases hQ : x ∈ T.Q_0
    · by_cases ha : x ∈ st.curSt.activeSet
      · have hA := hsub ha
        rw [dite_eq_left hQ, dite_eq_left hA]
        have e2 : μ (.inr ⟨x, hA⟩) = P.q := ite_eq_left ((hinr _).2 ha)
        have e4 : F (.inr ⟨x, hA⟩) = f (resP T ⟨x, hQ⟩) := by simp [F, hQ]
        have e5 : pS (B := A₀) (.inl ⟨x, hA⟩) = x := rfl
        have e6 : pS (B := A₀) (.inr ⟨x, hA⟩) = x := rfl
        rw [e2, e4, e5, e6, site_resP, site_bitP]
        by_cases hm : st.portMass x = 1
        · have e1 : μ (.inl ⟨x, hA⟩) = P.w := ite_eq_left ((hinl _).2 ⟨ha, hm⟩)
          rw [e1]
          by_cases hrm : x ∈ st.remSlots
          · have e3 : F (.inl ⟨x, hA⟩) = f (bitP T ⟨x, hQ⟩) := by simp [F, hQ, hrm]
            rw [e3]
            unfold tilePortMass2
            simp only [site_resP, site_bitP, bit_resP, bit_bitP, ha, not_true_eq_false, ↓reduceIte, hrm,
              Bool.false_eq_true]
            exact (add_comm _ _).le
          · have e3 : F (.inl ⟨x, hA⟩) = f (resP T ⟨x, hQ⟩) := by simp [F, hQ, hrm]
            rw [e3]
            unfold tilePortMass2
            simp only [site_resP, site_bitP, bit_resP, bit_bitP, ha, not_true_eq_false, ↓reduceIte, hrm,
              Bool.false_eq_true, hm, zero_mul, add_zero]
            rw [← add_mul, hwq]
        · have hrm : x ∉ st.remSlots := fun h => hm (hone x h ha)
          have e1 : μ (.inl ⟨x, hA⟩) = 0 := ite_eq_right fun h => hm ((hinl _).1 h).2
          rw [e1]
          unfold tilePortMass2
          simp only [site_resP, site_bitP, bit_resP, bit_bitP, ha, not_true_eq_false, ↓reduceIte, hrm,
            Bool.false_eq_true, (htwo x ha).resolve_left hm, zero_mul, add_zero, zero_add, le_refl]
      · refine le_trans (le_of_eq ?_) hr
        rw [dite_eq_left hQ]
        unfold tilePortMass2
        simp [ha]
    · rw [dite_eq_right hQ]; exact hr
  have hk : ∀ x y, 0 ≤ (if x ∈ M.act ∧ y ∈ M.act then massP M x * massP M y * ‖siteK M x y‖ else 0) := by
    intro x y
    split_ifs with h
    · exact mul_nonneg (mul_nonneg (hpos x (hact ▸ h.1)).le (hpos y (hact ▸ h.2)).le) (norm_nonneg _)
    · exact le_rfl
  have hk0 : ∀ x y, (if x ∈ M.act ∧ y ∈ M.act then massP M x * massP M y * ‖siteK M x y‖ else 0) =
      massP M x * massP M y * ‖siteK M x y‖ := fun x y => by
    split_ifs with h
    · rfl
    · unfold siteK; rw [Matrix.of_apply, ite_eq_right h, norm_zero, mul_zero]
  have h1 := dominated_form hnn hdom _ hk hμ
  simp_rw [hk0] at h1
  have h2 : portD T st f ≤ portForm A₀ P.w P.q M F := by
    rw [portForm_site]
    unfold portD gForm
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h1) (by norm_num)
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [portW_site hX hnn]
  rw [← portD_eq]
  refine h2.trans ((hglob F v).trans (mul_le_mul_of_nonneg_left ?_ hC))
  unfold tEnergy splitEnergy
  refine add_le_add ?_ le_rfl
  unfold Traces.vecNormSq
  rw [sum_ports fun a => ‖f a - v (portSite T a)‖ ^ 2, sum_dite, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib, sum_dite A₀]
  refine Finset.sum_le_sum fun x _ => ?_
  have hR : 0 ≤ if h : x ∈ T.Q_0 then ‖f (resP T ⟨x, h⟩) - v (portSite T (resP T ⟨x, h⟩))‖ ^ 2 +
      ‖f (bitP T ⟨x, h⟩) - v (portSite T (bitP T ⟨x, h⟩))‖ ^ 2 else 0 := by split_ifs <;> positivity
  by_cases hA : x ∈ A₀
  · rw [dite_eq_left hA]
    change P.w * ‖F (.inl ⟨x, hA⟩) - v x‖ ^ 2 + P.q * ‖F (.inr ⟨x, hA⟩) - v x‖ ^ 2 ≤ _
    by_cases hQ : x ∈ T.Q_0
    · rw [dite_eq_left hQ, site_resP, site_bitP]
      have e4 : F (.inr ⟨x, hA⟩) = f (resP T ⟨x, hQ⟩) := by simp [F, hQ]
      have hw1 : P.w ≤ 1 := by linarith
      have hq1 : P.q ≤ 1 := by linarith
      have n1 := sq_nonneg ‖f (resP T ⟨x, hQ⟩) - v x‖
      have n2 := sq_nonneg ‖f (bitP T ⟨x, hQ⟩) - v x‖
      rw [e4]
      by_cases hrm : x ∈ st.remSlots
      · have e3 : F (.inl ⟨x, hA⟩) = f (bitP T ⟨x, hQ⟩) := by simp [F, hQ, hrm]
        rw [e3]; nlinarith
      · have e3 : F (.inl ⟨x, hA⟩) = f (resP T ⟨x, hQ⟩) := by simp [F, hQ, hrm]
        rw [e3, ← add_mul, hwq, one_mul]; linarith
    · have e3 : F (.inl ⟨x, hA⟩) = v x := by simp [F, hQ]
      have e4 : F (.inr ⟨x, hA⟩) = v x := by simp [F, hQ]
      rw [e3, e4]; simpa using hR
  · rw [dite_eq_right hA]; exact hR

/-- **The comparison with the local Gram matrix from `BroadN`**, by the choice `v = 0`. -/
theorem broadG_of_broadN {C : ℝ} (hC : 0 ≤ C) (h : BroadN T C st) : BroadG T (4 * C) st := by
  intro f
  have h1 := h f 0
  have h2 : tEnergy T f 0 = Traces.vecNormSq f := by
    unfold tEnergy splitEnergy torusGradNormSq
    simp
  rw [← portD_eq, h2] at h1
  have h3 := mul_le_mul_of_nonneg_left ((tile_local_energy_coercive T).1 f) hC
  unfold gramE
  linarith

end

end Anderson3D.OrdinaryTile.GapAPre
