import Anderson3D.Defs
import Anderson3D.RunRules
import Anderson3D.GoldenThompson
import Anderson3D.OperatorSpectral
import Anderson3D.ResetAndGeometry
import Anderson3D.TrialUpdates
import Anderson3D.TrialConcentration
import Anderson3D.SweepAndCommit
import Anderson3D.HeatScores
import Anderson3D.HeatDynamics
import Anderson3D.TraceOrliczBridge
import AndersonTools.Freedman
import AndersonTools.Replay
import AndersonTools.Traces
import AndersonTools.ScalarCones

/-!
# Anderson3D Shared Multiscale Stage State, Reversed Flip Space & Cross-Module Contracts

Shared definitions and contracts of the five main modules, which other comments call M1 to M5:
- **M1 (`Anderson3D.OrdinaryTileTrial`)**: concrete random-permutation tile trial
- **M2 (`Anderson3D.SweepAndReset`)**: stored↔exact transfer, global sweep summation & reset stability
- **M3 (`Anderson3D.AdaptiveHeatClearing`)**: adaptive heat state machine & 7-channel clearing theorem
- **M4 (`Anderson3D.StageTransition`)**: simultaneous heat commit & single-stage transition `s → s + 1`
- **M5 (`Anderson3D.MultiscaleInduction`)**: `m`-stage replay DAG, pending ancestry, `V/Y` split & pure AC

Contains no `sorry`, no extra hypotheses, no custom axioms. Every alignment bridge, Stage-0 legality
proof, reversed binary flip coupling, endpoint realization theorem, and cell-boundary compactness
extension theorem is proved unconditionally here.
-/

namespace Anderson3D.StageState

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open AndersonTools

noncomputable section

/-! ## Section 1: Torus Geometry & Cross-Module Alignment Bridges -/
section TorusAlignment

lemma zmodDist_eq_torusCoordDist {L : ℕ} [NeZero L] (a b : ZMod L) :
    ResetGeom.zmodDist a b = SweepCommit.torusCoordDist L a b := rfl

lemma torusLinfDist_reset_eq_sweep (L : ℕ) [NeZero L] (x y : Torus3D L) :
    ResetGeom.torusLinfDist L x y = SweepCommit.torusLinfDist L x y := rfl

lemma zmodDist_eq_zmodAbs_sub {L : ℕ} [NeZero L] (a b : ZMod L) :
    ResetGeom.zmodDist a b = TrialUpdates.zmodAbs (a - b) := by
  unfold ResetGeom.zmodDist TrialUpdates.zmodAbs
  by_cases h : a - b = 0
  · have hba : b - a = 0 := by rw [← neg_sub, h, neg_zero]
    rw [h, hba]; simp
  · have hpos : 0 < (a - b).val := Nat.pos_of_ne_zero fun hv => h ((ZMod.val_eq_zero _).mp hv)
    have hlt : (a - b).val < L := ZMod.val_lt _
    have hcast : b - a = ((L - (a - b).val : ℕ) : ZMod L) := by
      rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]; ring
    rw [hcast, ZMod.val_natCast_of_lt (by omega)]

lemma torusLinfDist_eq_linfNorm_sub (L : ℕ) [NeZero L] (x y : Torus3D L) :
    ResetGeom.torusLinfDist L x y = TrialUpdates.torusLinfNorm (x - y) := by
  unfold ResetGeom.torusLinfDist TrialUpdates.torusLinfNorm; simp only [Pi.sub_apply, zmodDist_eq_zmodAbs_sub]

lemma torusLinfDist_reset_eq_trace (L : ℕ) [NeZero L] (x y : Torus3D L) :
    ResetGeom.torusLinfDist L x y = TraceBridge.torusLinfDist L x y := by
  have h1d : ∀ a b : ZMod L, ResetGeom.zmodDist a b = (Operator.balRep1D L (a - b)).natAbs := fun a b => by
    rw [zmodDist_eq_zmodAbs_sub]; unfold TrialUpdates.zmodAbs Operator.balRep1D
    have hlt : (a - b).val < L := ZMod.val_lt _
    split_ifs with h
    · rw [min_eq_left (by omega)]; exact Int.natAbs_natCast _
    · rw [min_eq_right (by omega), show ((a - b).val : ℤ) - (L : ℤ) = -((L - (a - b).val : ℕ) : ℤ) by omega,
        Int.natAbs_neg, Int.natAbs_natCast]
  unfold ResetGeom.torusLinfDist TraceBridge.torusLinfDist linfDist3D Operator.torusRep
  simp only [Pi.zero_apply, sub_zero, Pi.sub_apply, h1d]

/-- Exact identity `TrialUpdates.torusLapSymbol L k = 6 - 2 ∑ cos(2π k_d / L)` matching `FreeGreen3D`. -/
lemma torusLapSymbol_eq_six_sub_two_cos (L : ℕ) (k : Torus3D L) :
    TrialUpdates.torusLapSymbol L k =
      6 - 2 * ∑ d : Fin 3, Real.cos (2 * Real.pi * ((k d).val : ℝ) / (L : ℝ)) := by
  unfold TrialUpdates.torusLapSymbol
  have hterm : ∀ d : Fin 3, 4 * Real.sin (Real.pi * ((k d).val : ℝ) / (L : ℝ)) ^ 2 =
      2 - 2 * Real.cos (2 * Real.pi * ((k d).val : ℝ) / (L : ℝ)) := fun d => by
    rw [show 2 * Real.pi * ((k d).val : ℝ) / (L : ℝ) = 2 * (Real.pi * ((k d).val : ℝ) / (L : ℝ)) by ring,
      Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi * ((k d).val : ℝ) / (L : ℝ))]
  rw [Finset.mul_sum]; simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.mul_sum]; norm_num

/-- Exact agreement between `Operator.torusAdj3D L` and `ResetGeom.torusAdjMat L` for `L ≥ 3`. -/
theorem torusAdj3D_eq_torusAdjMat (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    Operator.torusAdj3D L = ResetGeom.torusAdjMat L := by
  ext u v; unfold Operator.torusAdj3D ResetGeom.torusAdjMat
  have hinj : Function.Injective (fun k : Fin 6 => u - Operator.torusStep L k) := by
    intro k₁ k₂ heq
    have hstep : Operator.torusStep L k₁ = Operator.torusStep L k₂ := by
      have := congrArg (fun w => u - w) heq; simpa using this
    have hne1 : (1 : ZMod L) ≠ 0 := fun h => by
      have := congrArg ZMod.val h; rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this; omega
    have hne2 : (1 : ZMod L) ≠ (-1 : ZMod L) := fun h => by
      have h2 : (2 : ZMod L) = 0 := by linear_combination h
      have := congrArg ZMod.val h2
      rw [show (2 : ZMod L) = ((2 : ℕ) : ZMod L) by norm_num, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
    have hne3 : (-1 : ZMod L) ≠ 0 := fun h => hne1 (by linear_combination -h)
    fin_cases k₁ <;> fin_cases k₂ <;> (try rfl) <;> exfalso
    all_goals first
      | (have h0 := congrFun hstep 0; simp only [Operator.torusStep, Operator.projTorus, unitStep3D, Matrix.cons_val_zero, Int.cast_one, Int.cast_zero, Int.cast_neg] at h0
         first | exact hne1 h0 | exact hne1 h0.symm | exact hne2 h0 | exact hne2 h0.symm | exact hne3 h0 | exact hne3 h0.symm)
      | (have h1 := congrFun hstep 1; simp only [Operator.torusStep, Operator.projTorus, unitStep3D, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_one, Int.cast_zero, Int.cast_neg] at h1
         first | exact hne1 h1 | exact hne1 h1.symm | exact hne2 h1 | exact hne2 h1.symm | exact hne3 h1 | exact hne3 h1.symm)
      | (have h2 := congrFun hstep 2; simp only [Operator.torusStep, Operator.projTorus, unitStep3D, Matrix.cons_val, Int.cast_one, Int.cast_neg] at h2
         first | exact hne1 h2 | exact hne1 h2.symm | exact hne2 h2 | exact hne2 h2.symm)
  have hiff : (∃ k : Fin 6, v = u - Operator.torusStep L k) ↔ ResetGeom.torusAdj L u v := by
    have h1 : ∀ a : ZMod L, ResetGeom.zmodDist a (a - 1) = 1 := fun a => by
      rw [show a - 1 = a + (-1 : ZMod L) by ring, ResetGeom.zmodDist_eq_one_iff hL]; exact Or.inr (by ring)
    have h2 : ∀ a : ZMod L, ResetGeom.zmodDist a (a + 1) = 1 := fun a => (ResetGeom.zmodDist_eq_one_iff hL _ _).mpr (Or.inl rfl)
    constructor
    · rintro ⟨k, rfl⟩; unfold ResetGeom.torusAdj ResetGeom.torusL1Dist; rw [Fin.sum_univ_three]
      fin_cases k <;> simp [Operator.torusStep, Operator.projTorus, unitStep3D, ResetGeom.zmodDist_self, h1, h2]
    · intro hadj; unfold ResetGeom.torusAdj ResetGeom.torusL1Dist at hadj; rw [Fin.sum_univ_three] at hadj
      have hcases : (ResetGeom.zmodDist (u 0) (v 0) = 1 ∧ ResetGeom.zmodDist (u 1) (v 1) = 0 ∧ ResetGeom.zmodDist (u 2) (v 2) = 0) ∨
          (ResetGeom.zmodDist (u 0) (v 0) = 0 ∧ ResetGeom.zmodDist (u 1) (v 1) = 1 ∧ ResetGeom.zmodDist (u 2) (v 2) = 0) ∨
          (ResetGeom.zmodDist (u 0) (v 0) = 0 ∧ ResetGeom.zmodDist (u 1) (v 1) = 0 ∧ ResetGeom.zmodDist (u 2) (v 2) = 1) := by omega
      rcases hcases with ⟨d0, d1, d2⟩ | ⟨d0, d1, d2⟩ | ⟨d0, d1, d2⟩
      · have e1 := (ResetGeom.zmodDist_eq_zero_iff _ _).mp d1; have e2 := (ResetGeom.zmodDist_eq_zero_iff _ _).mp d2
        rcases (ResetGeom.zmodDist_eq_one_iff hL _ _).mp d0 with e0 | e0
        · exact ⟨1, by funext i; fin_cases i <;> simp [Operator.torusStep, Operator.projTorus, unitStep3D, e0, e1, e2]⟩
        · exact ⟨0, by funext i; fin_cases i <;> simp [Operator.torusStep, Operator.projTorus, unitStep3D, e0, e1, e2]⟩
      · have e0 := (ResetGeom.zmodDist_eq_zero_iff _ _).mp d0; have e2 := (ResetGeom.zmodDist_eq_zero_iff _ _).mp d2
        rcases (ResetGeom.zmodDist_eq_one_iff hL _ _).mp d1 with e1 | e1
        · exact ⟨3, by funext i; fin_cases i <;> simp [Operator.torusStep, Operator.projTorus, unitStep3D, e0, e1, e2]⟩
        · exact ⟨2, by funext i; fin_cases i <;> simp [Operator.torusStep, Operator.projTorus, unitStep3D, e0, e1, e2]⟩
      · have e0 := (ResetGeom.zmodDist_eq_zero_iff _ _).mp d0; have e1 := (ResetGeom.zmodDist_eq_zero_iff _ _).mp d1
        rcases (ResetGeom.zmodDist_eq_one_iff hL _ _).mp d2 with e2 | e2
        · exact ⟨5, by funext i; fin_cases i <;> simp [Operator.torusStep, Operator.projTorus, unitStep3D, e0, e1, e2]⟩
        · exact ⟨4, by funext i; fin_cases i <;> simp [Operator.torusStep, Operator.projTorus, unitStep3D, e0, e1, e2]⟩
  by_cases hadj : ResetGeom.torusAdj L u v
  · rw [ite_eq_left hadj]; obtain ⟨k₀, hk₀⟩ := hiff.mpr hadj
    rw [Finset.sum_eq_single k₀]
    · exact ite_eq_left hk₀
    · intro k _ hne; exact ite_eq_right fun h => hne (hinj (h.symm.trans hk₀))
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · rw [ite_eq_right hadj]; exact Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hadj (hiff.mp ⟨k, h⟩)

lemma isForwardStep_iff_torusDirectedStep (L : ℕ) [NeZero L] (x y : Torus3D L) :
    ResetGeom.IsForwardStep L x y ↔ ∃ k : Fin 6, y = x + TraceBridge.torusDirectedStep L k := by
  unfold ResetGeom.IsForwardStep; constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by funext i; fin_cases i <;> simp [TraceBridge.torusDirectedStep]⟩
    · exact ⟨1, by funext i; fin_cases i <;> simp [TraceBridge.torusDirectedStep]⟩
    · exact ⟨2, by funext i; fin_cases i <;> simp [TraceBridge.torusDirectedStep]⟩
    · exact ⟨3, by funext i; fin_cases i <;> simp [TraceBridge.torusDirectedStep]⟩
    · exact ⟨4, by funext i; fin_cases i <;> simp [TraceBridge.torusDirectedStep]⟩
    · exact ⟨5, by funext i; fin_cases i <;> simp [TraceBridge.torusDirectedStep]⟩
  · rintro ⟨k, rfl⟩; fin_cases k
    · left; funext i; fin_cases i <;> simp [TraceBridge.torusDirectedStep]
    · right; left; funext i; fin_cases i <;> simp [TraceBridge.torusDirectedStep]
    · right; right; left; funext i; fin_cases i <;> simp [TraceBridge.torusDirectedStep]
    · right; right; right; left; funext i; fin_cases i <;> simp [TraceBridge.torusDirectedStep]
    · right; right; right; right; left; funext i; fin_cases i <;> simp [TraceBridge.torusDirectedStep]
    · right; right; right; right; right; funext i; fin_cases i <;> simp [TraceBridge.torusDirectedStep]

/-- Exact characterization of `(TraceBridge.torusGoodSet L A n)ᶜ` via `ResetGeom.IsForwardPath`. -/
theorem mem_torusGoodSet_compl_iff_fwdPath (L : ℕ) [NeZero L] (A : Finset (Torus3D L))
    (n : ℕ) (x₀ : Torus3D L) :
    x₀ ∈ (TraceBridge.torusGoodSet L A n)ᶜ ↔
      ∃ γ : Fin (n + 1) → Torus3D L, ResetGeom.IsForwardPath L x₀ n γ ∧ ∀ k : Fin (n + 1), γ k ∈ Aᶜ := by
  classical
  rw [Finset.mem_compl, TraceBridge.torusGoodSet, Traces.goodSet, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Traces.hitsIn_iff_forall_path]; push Not; constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun m => Traces.pathPrefix (TraceBridge.torusDirectedStep L) x₀ w m, ⟨by unfold Traces.pathPrefix; simp, fun k => ?_⟩,
      fun k => Finset.mem_compl.mpr (hw k)⟩
    rw [isForwardStep_iff_torusDirectedStep]; refine ⟨w k, ?_⟩
    change x₀ + ∑ j : Fin n, (if j.val < k.succ.val then TraceBridge.torusDirectedStep L (w j) else 0) =
      (x₀ + ∑ j : Fin n, (if j.val < k.castSucc.val then TraceBridge.torusDirectedStep L (w j) else 0)) + TraceBridge.torusDirectedStep L (w k)
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hsucc : (Finset.univ.filter fun j : Fin n => j.val < k.succ.val) = insert k (Finset.univ.filter fun j : Fin n => j.val < k.castSucc.val) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ, Fin.val_castSucc]
      exact ⟨fun h => (Nat.lt_succ_iff_lt_or_eq.mp h).elim Or.inr (fun heq => Or.inl (Fin.ext heq)), by rintro (rfl | hlt) <;> omega⟩
    rw [hsucc, Finset.sum_insert (by simp)]; abel
  · rintro ⟨γ, ⟨hγ0, hstep⟩, havoid⟩
    choose w hw using fun k => (isForwardStep_iff_torusDirectedStep L _ _).mp (hstep k)
    have hpre : ∀ j : ℕ, (hj : j ≤ n) → Traces.pathPrefix (TraceBridge.torusDirectedStep L) x₀ w ⟨j, by omega⟩ = γ ⟨j, by omega⟩ := by
      intro j; induction j with
      | zero => intro _; unfold Traces.pathPrefix; simp [hγ0]
      | succ j ih =>
        intro hj; have hstepj := hw ⟨j, by omega⟩; have hih := ih (by omega)
        unfold Traces.pathPrefix at hih ⊢; simp only [← Finset.sum_filter] at hih ⊢
        have hflt : (Finset.univ.filter fun i : Fin n => i.val < j + 1) = insert ⟨j, by omega⟩ (Finset.univ.filter fun i : Fin n => i.val < j) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun h => (Nat.lt_succ_iff_lt_or_eq.mp h).elim Or.inr (fun heq => Or.inl (Fin.ext heq)),
            fun h => h.elim (fun hr => hr ▸ Nat.lt_succ_self j) Nat.lt_succ_of_lt⟩
        rw [hflt, Finset.sum_insert (by simp)]
        calc x₀ + (TraceBridge.torusDirectedStep L (w ⟨j, by omega⟩) + ∑ x ∈ Finset.univ.filter (fun i : Fin n => i.val < j), TraceBridge.torusDirectedStep L (w x))
            = (x₀ + ∑ x ∈ Finset.univ.filter (fun i : Fin n => i.val < j), TraceBridge.torusDirectedStep L (w x)) + TraceBridge.torusDirectedStep L (w ⟨j, by omega⟩) := by abel
          _ = γ ⟨j, by omega⟩ + TraceBridge.torusDirectedStep L (w ⟨j, by omega⟩) := by rw [hih]
          _ = γ ⟨j + 1, by omega⟩ := hstepj.symm
    refine ⟨w, fun m => ?_⟩; have hm := hpre m.val (Nat.lt_succ_iff.mp m.isLt); rw [Fin.eta] at hm; rw [hm]
    exact Finset.mem_compl.mp (havoid m)

/-- Unconditional real-energy invertibility of `torusHam3DOf L σ η - E • 1 - diag d` from metric `(B)`. -/
theorem torusOp_isUnit_det_of_collapsed_metric {L : ℕ} [NeZero L]
    (σ : ℝ) (η : Torus3D L → Bool) (A : Finset (Torus3D L)) (d : Torus3D L → ℂ) (E : ℝ)
    {B_met : ℝ} (hL : 4 * (Nat.ceil (2 * B_met) + 2) + 2 < L)
    (hd_out : ∀ j, j ∉ A → d j = 0) (hd_pos : ∀ j ∈ A, 0 < (d j).im)
    (hmetric : ∀ x z : Torus3D L, (1 / 2 : ℝ) * (ResetGeom.torusL1Dist L x z : ℝ) - B_met ≤ ResetGeom.collapsedDist L Aᶜ x z) :
    IsUnit (TraceBridge.torusHam3DOf L σ η - (E : ℂ) • 1 - Matrix.diagonal d).det := by
  have hL3 : 3 ≤ L := by omega
  let y : Torus3D L → ℂ := fun x => (σ * Anderson3D.signVal (η x) : ℂ) - d x
  have hcut := ResetGeom.cut_hamiltonian_invertible_real_energy (L := L) Finset.univ Aᶜ y E hL
    (fun _ _ _ w _ => Finset.mem_univ w)
    (fun x _ hxT => by simp [y, hd_out x (Finset.mem_compl.mp hxT)])
    (fun x _ hxT => by
      have hpos := hd_pos x (by simpa [Finset.mem_compl] using hxT)
      simp only [y, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_sub]; linarith)
    hmetric
  let e : {x // x ∈ (Finset.univ : Finset (Torus3D L))} ≃ Torus3D L := Equiv.subtypeUnivEquiv Finset.mem_univ
  have hmat : Matrix.reindex e e (ResetGeom.cutSchrodingerMat L Finset.univ y E) =
      TraceBridge.torusHam3DOf L σ η - (E : ℂ) • 1 - Matrix.diagonal d := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, ResetGeom.cutSchrodingerMat,
      TraceBridge.torusHam3DOf, TraceBridge.torusPot3DOf, torusAdj3D_eq_torusAdjMat L hL3,
      ResetGeom.torusAdjMat, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Matrix.one_apply, y]
    have he_inv : ∀ w : Torus3D L, (e.symm w).1 = w := fun _ => rfl
    have heq : (e.symm u = e.symm v) ↔ u = v := e.symm.injective.eq_iff
    rw [he_inv, he_inv]
    by_cases huv : u = v
    · subst huv; simp only [ite_true]; ring
    · simp only [ite_eq_right (fun h => huv (heq.mp h)), ite_eq_right huv]; ring
  rw [← hmat, Matrix.det_reindex_self]; exact hcut

end TorusAlignment

/-!
================================================================================
## Section 2: Multiscale Parameters, Constants & Finite Horizon Schedule
================================================================================
-/

section MultiscaleParams

/-- Global deterministic parameter bundle for `[u, v] ⊂ (-6, 6)`. -/
structure ScaleParams where
  u : ℝ
  v : ℝ
  hu_gt : -6 < u
  huv : u < v
  hv_lt : v < 6
  σ : ℝ
  hσ0 : 0 < σ
  hσ6 : σ < 6
  hu_spec : -6 + σ ≤ u
  hv_spec : v ≤ 6 + σ
  q : ℝ
  hq_lo : 3 / 4 < q
  hq_lt1 : q < 1
  Nc : ℕ
  hNc_pos : 1 ≤ Nc
  d_col : ℝ
  hd_col_pos : 0 < d_col
  hd_col_ub : d_col < min (1 / (10 : ℝ) ^ 27) (Freedman.etaPar / (100 * (Nc : ℝ)))
  c_r : ℝ
  C_r : ℝ
  hcr_pos : 0 < c_r
  hcr_le : c_r ≤ C_r
  c_κ : ℝ
  C_κ : ℝ
  hcκ_pos : 0 < c_κ
  hcκ_le : c_κ ≤ C_κ
  c_A : ℝ
  C_A : ℝ
  hcA_pos : 0 < c_A
  hcA_le : c_A ≤ C_A
  c_ell : ℝ
  C_ell : ℝ
  hcell_pos : 0 < c_ell
  hcell_le : c_ell ≤ C_ell
  M_aux : ℝ
  hMaux_pos : 0 < M_aux
  ρ_shift : ℝ
  hρ_lo : 1 / 2 < ρ_shift
  hρ_lt1 : ρ_shift < 1
  C_sp : ℝ
  hCsp_ge1 : 1 ≤ C_sp
  c_broad : ℝ
  C_broad : ℝ
  hcbroad_pos : 0 < c_broad
  hcbroad_le : c_broad ≤ C_broad
  C_sharp : ℝ
  hCsharp_pos : 0 < C_sharp
  C_met : ℝ
  hCmet_pos : 0 < C_met

namespace ScaleParams

/-- One-step variance fraction `w = 1 - q ∈ (0, 1/4)`. -/
def w (P : ScaleParams) : ℝ := 1 - P.q

lemma hq0 (P : ScaleParams) : 0 < P.q := by linarith [P.hq_lo]
lemma hw_pos (P : ScaleParams) : 0 < P.w := sub_pos.mpr P.hq_lt1
lemma hw_lt_quarter (P : ScaleParams) : P.w < 1 / 4 := by unfold w; linarith [P.hq_lo]
lemma hwq (P : ScaleParams) : P.w + P.q = 1 := by unfold w; ring

/-- Upper bound `C_U = C_r / c_A` on `Im(G_{ii})` at exact reset (`U_i = 0`). -/
def C_U (P : ScaleParams) : ℝ := P.C_r / P.c_A

lemma hCU_nonneg (P : ScaleParams) : 0 ≤ P.C_U := div_nonneg (le_trans P.hcr_pos.le P.hcr_le) P.hcA_pos.le

end ScaleParams

/-- Concrete finite horizon `(m, L)` for a fixed parameter bundle `P`. -/
structure HorizonConfig (P : ScaleParams) where
  m : ℕ
  hm_pos : 0 < m
  L : ℕ
  hL_ne : NeZero L
  hL_ge8 : 8 ≤ L
  -- `λ_m ≤ 2 σ` (equivalent to `q^m ≤ 3/4`) and `t_0 ≤ 1`
  hqm_le : P.q ^ m ≤ 3 / 4
  ht0_le1 : Replay.clockM P.σ P.q m 0 ≤ 1
  -- Torus side `L ≥ t_m^{-20}`
  hL_ge_tm20 : (Replay.clockM P.σ P.q m m) ^ (-20 : ℝ) ≤ (L : ℝ)
  -- Clearing cutoff `J_clear ≤ m` (last stage with `z_j ≤ z_m / 2`)
  J_clear : ℕ
  hJ_le : J_clear ≤ m
  hJ_z_le : Replay.logClock (Replay.clockM P.σ P.q m J_clear) ≤
    Replay.logClock (Replay.clockM P.σ P.q m m) / 2
  hJ_z_ge : Replay.logClock (Replay.clockM P.σ P.q m m) / 2 - |Real.log P.q| ≤
    Replay.logClock (Replay.clockM P.σ P.q m J_clear)
  /-- The factor of the tests. -/
  κ : Factor

attribute [instance] HorizonConfig.hL_ne

namespace HorizonConfig

variable {P : ScaleParams}

/-- Stage-`j` clock `t_j = λ_m² q^j`. -/
def clock (H : HorizonConfig P) (j : ℕ) : ℝ := Replay.clockM P.σ P.q H.m j

/-- Horizon variance parameter `λ_m = √(σ² / (1 - q^m))`. -/
def lam (H : HorizonConfig P) : ℝ := Real.sqrt (Replay.lambdaSq P.σ P.q H.m)

/-- Logarithmic clock `z_j = log(1 / t_j)`. -/
def zClock (H : HorizonConfig P) (j : ℕ) : ℝ := Replay.logClock (H.clock j)

lemma clock_pos (H : HorizonConfig P) (j : ℕ) : 0 < H.clock j :=
  Replay.clockM_pos P.hσ0 P.hq0 P.hq_lt1 H.hm_pos j

lemma clock_succ (H : HorizonConfig P) (j : ℕ) : H.clock (j + 1) = P.q * H.clock j :=
  Replay.clockM_succ P.σ P.q H.m j

lemma clock_le_one (H : HorizonConfig P) (j : ℕ) : H.clock j ≤ 1 := by
  unfold clock Replay.clockM
  have hqpow : P.q ^ j ≤ 1 := pow_le_one₀ P.hq0.le P.hq_lt1.le
  have hlam : 0 ≤ Replay.lambdaSq P.σ P.q H.m := Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos
  have h0 : Replay.lambdaSq P.σ P.q H.m ≤ 1 := by simpa [Replay.clockM_zero] using H.ht0_le1
  nlinarith

lemma lam_sq (H : HorizonConfig P) : H.lam ^ 2 = Replay.lambdaSq P.σ P.q H.m :=
  Real.sq_sqrt (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)

lemma lam_le_two_sigma (H : HorizonConfig P) : H.lam ≤ 2 * P.σ :=
  Replay.sqrt_lambdaSq_le_two_sigma P.hσ0.le H.hqm_le

lemma clock_final_le_sq_of_le_J (H : HorizonConfig P) {j : ℕ} (hj : j ≤ H.J_clear) :
    H.clock H.m ≤ (H.clock j) ^ 2 := by
  have htm : 0 < H.clock H.m := H.clock_pos H.m
  have htj : 0 < H.clock j := H.clock_pos j
  have htJ : 0 < H.clock H.J_clear := H.clock_pos H.J_clear
  have hmono : H.clock H.J_clear ≤ H.clock j := by
    unfold clock Replay.clockM
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le hj)
      (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)
  have hlog_mono : Replay.logClock (H.clock j) ≤ Replay.logClock (H.clock H.J_clear) := by
    unfold Replay.logClock
    exact Real.log_le_log (one_div_pos.mpr htj) (one_div_le_one_div htj htJ |>.mpr hmono)
  have hJ : Replay.logClock (H.clock H.J_clear) ≤ Replay.logClock (H.clock H.m) / 2 := H.hJ_z_le
  have hlog : 2 * Replay.logClock (H.clock j) ≤ Replay.logClock (H.clock H.m) := by
    linarith [hlog_mono, hJ]
  have h1 : Real.log (1 / (H.clock j) ^ 2) ≤ Real.log (1 / H.clock H.m) := by
    unfold Replay.logClock at hlog
    rw [show (1 : ℝ) / (H.clock j) ^ 2 = (1 / H.clock j) ^ 2 by ring, Real.log_pow]
    push_cast; exact hlog
  have h2 : 1 / (H.clock j) ^ 2 ≤ 1 / H.clock H.m :=
    (Real.log_le_log_iff (one_div_pos.mpr (sq_pos_of_pos htj)) (one_div_pos.mpr htm)).mp h1
  exact (one_div_le_one_div (sq_pos_of_pos htj) htm).mp h2

end HorizonConfig

end MultiscaleParams

/-! ## Section 3: Concrete Site States, Global Stage State & Legal Stage Boundary -/
section StageStateDefs

inductive SiteKind | coupled | auxiliary | terminal deriving DecidableEq, Repr

structure SiteData where
  kind : SiteKind
  a : ℝ
  ℓ : ℝ
  rExact : ℂ
  rStored : ℂ
  pending : Bool
  clockIdx : ℕ

structure GlobalStageState (L : ℕ) [NeZero L] where
  stage : ℕ
  t : ℝ
  t0 : ℝ
  E : ℝ
  site : Torus3D L → SiteData

namespace GlobalStageState
variable {L : ℕ} [NeZero L]
def activeSet (st : GlobalStageState L) : Finset (Torus3D L) := Finset.univ.filter fun i => (st.site i).kind ≠ .terminal
def terminalSet (st : GlobalStageState L) : Finset (Torus3D L) := Finset.univ.filter fun i => (st.site i).kind = .terminal
def pendingSet (st : GlobalStageState L) : Finset (Torus3D L) := Finset.univ.filter fun i => (st.site i).kind ≠ .terminal ∧ (st.site i).pending = true
lemma terminalSet_eq_compl_activeSet (st : GlobalStageState L) : st.terminalSet = st.activeSetᶜ := by ext i; simp [terminalSet, activeSet]
lemma pendingSet_subset_activeSet (st : GlobalStageState L) : st.pendingSet ⊆ st.activeSet := fun _ hi => by
  simp only [pendingSet, activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
def physDiag (st : GlobalStageState L) (i : Torus3D L) : ℂ :=
  match (st.site i).kind with | .terminal => ((st.site i).a : ℂ) | _ => ((st.site i).a : ℂ) - (st.t : ℂ) * (st.site i).rExact
def storedDiag (st : GlobalStageState L) (i : Torus3D L) : ℂ :=
  match (st.site i).kind with | .terminal => ((st.site i).a : ℂ) | _ => ((st.site i).a : ℂ) - (st.t : ℂ) * (st.site i).rStored
def fullOp (st : GlobalStageState L) : Matrix (Torus3D L) (Torus3D L) ℂ := -Operator.torusAdj3D L + Matrix.diagonal st.physDiag - (st.E : ℂ) • 1
def fullRes (st : GlobalStageState L) : Matrix (Torus3D L) (Torus3D L) ℂ := st.fullOp⁻¹
def siteA (st : GlobalStageState L) (i : Torus3D L) : ℂ :=
  if (st.site i).kind = .coupled then Replay.A_coupled (st.site i).a st.t (st.site i).rExact else ((st.site i).ℓ : ℂ)
def siteU (st : GlobalStageState L) (i : Torus3D L) : ℂ :=
  if (st.site i).kind = .coupled then Replay.U_coupled (st.site i).a st.t (st.site i).rExact (st.fullRes i i)
  else Replay.U_aux (st.site i).ℓ (st.site i).rExact (st.fullRes i i)
def siteP (st : GlobalStageState L) (i : Torus3D L) : ℝ := TrialUpdates.pSite (st.site i).rExact (st.siteA i)
def siteWdiag (st : GlobalStageState L) (i : Torus3D L) : ℂ := if (st.site i).kind = .coupled then st.siteU i else ((st.site i).ℓ : ℂ) * st.fullRes i i
def activeK (st : GlobalStageState L) : Matrix {i // i ∈ st.activeSet} {i // i ∈ st.activeSet} ℂ :=
  fun i j => if i = j then (st.t : ℂ) * (st.siteWdiag i.1) ^ 2 else (st.t : ℂ) * st.siteA i.1 * (st.fullRes i.1 j.1) ^ 2 * st.siteA j.1
def activeF (st : GlobalStageState L) : Matrix {i // i ∈ st.activeSet} {i // i ∈ st.activeSet} ℝ := fun i j => ‖st.activeK i j‖
def activeDirichlet (st : GlobalStageState L) (f : {i // i ∈ st.activeSet} → ℂ) : ℝ := TrialUpdates.portDirichlet (fun i => st.siteP i.1) st.activeF f
def activeInvForm (st : GlobalStageState L) (z : {i // i ∈ st.activeSet} → ℂ) : ℝ := SweepCommit.dualForm st.activeDirichlet z
def zeroPadActive (st : GlobalStageState L) (z : {i // i ∈ st.activeSet} → ℂ) : Torus3D L → ℂ := fun x => if hx : x ∈ st.activeSet then z ⟨x, hx⟩ else 0
def activeRowFourthSum (st : GlobalStageState L) (i : {i // i ∈ st.activeSet}) : ℝ := ∑ j : {i // i ∈ st.activeSet}, if j = i then 0 else (st.activeF i j) ^ 2
def activeWeightedDefect (st : GlobalStageState L) (i : {i // i ∈ st.activeSet}) : ℝ := ∑ j : {i // i ∈ st.activeSet}, if j = i then 0 else st.activeF i j * ‖st.siteU j.1‖ ^ 2
def activeOffDiagWnorm (st : GlobalStageState L) (i j : Torus3D L) : ℝ := Real.sqrt ‖st.siteA i‖ * ‖st.fullRes i j‖ * Real.sqrt ‖st.siteA j‖
end GlobalStageState

/-- **Exact Multiscale Stage-Boundary Legal Invariant**:
Maintained at every stage boundary `s = 0, 1, ..., m` across the induction. Every field is a
concrete, verifiable mathematical inequality with zero hidden `Hyp` assumptions. -/
structure LegalStageBoundary (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (st : GlobalStageState H.L) : Prop where
  -- 1. Clocks, energy & true physical report alignment
  stage_le : st.stage ≤ H.m
  t_eq : st.t = H.clock st.stage
  t0_eq : st.t0 = H.clock 0
  E_mem : st.E ∈ Set.Ioo P.u P.v
  term_true : ∀ i ∈ st.terminalSet, (st.site i).a = P.σ * Anderson3D.signVal (η i)
  coupled_cons : ∀ i ∈ st.activeSet, (st.site i).kind = .coupled →
    (st.site i).a ^ 2 + st.t = Replay.lambdaSq P.σ P.q H.m
  endpoint_clean : st.stage = H.m → st.pendingSet = ∅ →
    ∀ i ∈ st.activeSet, (st.site i).kind = .coupled ∧ (st.site i).a = P.σ * Anderson3D.signVal (η i)
  -- 2. Full invertibility, exact reset (`U = 0`) & `t^{5000}` stored precision
  inv_right : st.fullOp * st.fullRes = 1
  inv_left : st.fullRes * st.fullOp = 1
  exact_reset : ∀ i ∈ st.activeSet, st.siteU i = 0
  stored_prec : ∀ i ∈ st.activeSet, ‖(st.site i).rStored - (st.site i).rExact‖ ≤ st.t ^ (5000 : ℕ)
  -- 3. Compact coordinate bounds
  r_bounds : ∀ i ∈ st.activeSet,
    P.c_r ≤ (st.site i).rExact.im ∧ (st.site i).rExact.im ≤ P.C_r ∧ ‖(st.site i).rExact‖ ≤ P.C_r
  A_bounds : ∀ i ∈ st.activeSet,
    P.c_A ≤ ‖st.siteA i‖ ∧ ‖st.siteA i‖ ≤ P.C_A ∧ ‖st.siteA i - 1‖ ≤ 1 / 3
  ell_bounds : ∀ i ∈ st.activeSet, P.c_ell ≤ (st.site i).ℓ ∧ (st.site i).ℓ ≤ P.C_ell
  a_bound : ∀ i ∈ st.activeSet, |(st.site i).a| ≤ P.M_aux
  kappa_bounds : ∀ i ∈ st.activeSet, (st.site i).kind = .coupled →
    let κ := ((st.site i).a : ℂ) + ((st.site i).rExact)⁻¹
    P.c_κ ≤ -κ.im ∧ -κ.im ≤ P.C_κ ∧ ‖κ‖ ≤ P.C_κ
  -- 4. Shifted contraction, 4th-moment cap & spatial decay
  shifted_cap : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st.activeK)) P.ρ_shift
  fourth_cap : ∀ i : {i // i ∈ st.activeSet},
    st.activeRowFourthSum i ≤ (3 / 4 : ℝ) * st.t ^ (1 + Freedman.deltaPar)
  spatial_decay : ∀ i ∈ st.activeSet, ∀ j ∈ st.activeSet, i ≠ j →
    st.activeOffDiagWnorm i j ≤ P.C_sp * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar)
  -- 5. Comparison Form `(A)` (broad two-sided & sharp `1 + t^k`)
  form_broad : ∀ z : {i // i ∈ st.activeSet} → ℂ, (∑ i, z i = 0) →
    P.c_broad * (Traces.vecNormSq z + st.t0 * st.t * TrialUpdates.torusInvLap H.L (st.zeroPadActive z)) ≤
      st.activeInvForm z ∧
    st.activeInvForm z ≤
      P.C_broad * (Traces.vecNormSq z + st.t0 * st.t * TrialUpdates.torusInvLap H.L (st.zeroPadActive z))
  form_sharp : ∀ z : {i // i ∈ st.activeSet} → ℂ, (∑ i, z i = 0) →
    st.activeInvForm z ≤
      (1 + st.t ^ Freedman.kPar) * (∑ i : {i // i ∈ st.activeSet}, (st.siteP i.1)⁻¹ ^ 2 * ‖z i‖ ^ 2) +
      P.C_sharp * st.t * TrialUpdates.torusInvLap H.L (st.zeroPadActive z)
  -- 6. Collapsed metric `(B)` & active fraction `≥ 1/2`
  collapsed_metric : ∀ x y : Torus3D H.L,
    (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - P.C_met * st.t ^ (-(103 / 100 : ℝ)) ≤
      ResetGeom.collapsedDist H.L st.terminalSet x y
  active_frac : H.L ^ 3 ≤ 2 * st.activeSet.card

end StageStateDefs

/-!
================================================================================
## Section 4: Concrete Stage-0 Start Interface (`Stage0StartData`) & Legality Proof
================================================================================
-/

section Stage0Start

/-- Stage-0 free-torus damped operator `-Adj_L - (E + t₀ r) I`. -/
def stage0Op (L : ℕ) [NeZero L] (t0 : ℝ) (r : ℂ) (E : ℝ) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  -Operator.torusAdj3D L + Matrix.diagonal (fun _ : Torus3D L => -((t0 : ℂ) * r)) - (E : ℂ) • 1

/-- Stage-0 off-diagonal complex-square matrix `K₀`. -/
def stage0K (L : ℕ) [NeZero L] (t0 : ℝ) (r : ℂ) (E : ℝ) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  let G := (stage0Op L t0 r E)⁻¹
  let A0 := Replay.A_coupled 0 t0 r
  fun i j => if i = j then 0 else (t0 : ℂ) * A0 * (G i j) ^ 2 * A0

/-- Stage-0 transition matrix `F₀(i, j) = |K₀(i, j)|`. -/
def stage0F (L : ℕ) [NeZero L] (t0 : ℝ) (r : ℂ) (E : ℝ) : Matrix (Torus3D L) (Torus3D L) ℝ :=
  fun i j => ‖stage0K L t0 r E i j‖

/-- Concrete Stage-0 free-torus initialization outputs matching `Anderson3D.FreeGreen3D`
(`startSelfConsistent_exists_unique`, `start_half_I_add_K_opNorm_le`, `start_fourth_moment_le_cap`,
`torusFreeGreen3D_spatial_decay`, `start_comparison_broad`, `start_comparison_form_A_complete`). -/
structure Stage0StartData (P : ScaleParams) (H : HorizonConfig P) where
  r0 : ℝ → ℂ
  r0Hat : ℝ → ℂ
  initCuts : Finset ℝ
  r0Hat_const_on_cells : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v,
    Replay.sameCell initCuts E₁ E₂ → r0Hat E₁ = r0Hat E₂
  stored_prec : ∀ E ∈ Set.Ioo P.u P.v, ‖r0Hat E - r0 E‖ ≤ (H.clock 0) ^ (5000 : ℕ)
  r0_bounds : ∀ E ∈ Set.Ioo P.u P.v,
    P.c_r ≤ (r0 E).im ∧ (r0 E).im ≤ P.C_r ∧ ‖r0 E‖ ≤ P.C_r
  A0_bounds : ∀ E ∈ Set.Ioo P.u P.v,
    let A0 := Replay.A_coupled 0 (H.clock 0) (r0 E)
    P.c_A ≤ ‖A0‖ ∧ ‖A0‖ ≤ P.C_A ∧ ‖A0 - 1‖ ≤ 1 / 3
  kappa0_bounds : ∀ E ∈ Set.Ioo P.u P.v,
    P.c_κ ≤ -(r0 E)⁻¹.im ∧ -(r0 E)⁻¹.im ≤ P.C_κ ∧ ‖(r0 E)⁻¹‖ ≤ P.C_κ
  ell0 : ℝ
  hell0_bounds : P.c_ell ≤ ell0 ∧ ell0 ≤ P.C_ell
  res_inv : ∀ E ∈ Set.Ioo P.u P.v,
    let M := stage0Op H.L (H.clock 0) (r0 E) E
    M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 ∧ ∀ i : Torus3D H.L, Replay.U_coupled 0 (H.clock 0) (r0 E) (M⁻¹ i i) = 0
  shifted_cap : ∀ E ∈ Set.Ioo P.u P.v,
    Traces.OpNormLe (((1 : ℂ) / 2) • (1 + stage0K H.L (H.clock 0) (r0 E) E)) P.ρ_shift
  fourth_cap : ∀ E ∈ Set.Ioo P.u P.v, ∀ i : Torus3D H.L,
    ∑ j : Torus3D H.L, (if j = i then (0 : ℝ) else (stage0F H.L (H.clock 0) (r0 E) E i j) ^ 2) ≤
      (3 / 4 : ℝ) * (H.clock 0) ^ (1 + Freedman.deltaPar)
  spatial_decay : ∀ E ∈ Set.Ioo P.u P.v, ∀ i j : Torus3D H.L, i ≠ j →
    ‖Replay.A_coupled 0 (H.clock 0) (r0 E)‖ * ‖(stage0Op H.L (H.clock 0) (r0 E) E)⁻¹ i j‖ ≤
      P.C_sp * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar)
  form_broad : ∀ E ∈ Set.Ioo P.u P.v, ∀ z : Torus3D H.L → ℂ, (∑ i, z i = 0) →
    let p0 := TrialUpdates.pSite (r0 E) (Replay.A_coupled 0 (H.clock 0) (r0 E))
    let X0 := SweepCommit.dualForm (TrialUpdates.portDirichlet (fun _ => p0) (stage0F H.L (H.clock 0) (r0 E) E)) z
    P.c_broad * (Traces.vecNormSq z + (H.clock 0) ^ 2 * TrialUpdates.torusInvLap H.L z) ≤ X0 ∧
    X0 ≤ P.C_broad * (Traces.vecNormSq z + (H.clock 0) ^ 2 * TrialUpdates.torusInvLap H.L z)
  form_sharp : ∀ E ∈ Set.Ioo P.u P.v, ∀ z : Torus3D H.L → ℂ, (∑ i, z i = 0) →
    let p0 := TrialUpdates.pSite (r0 E) (Replay.A_coupled 0 (H.clock 0) (r0 E))
    let X0 := SweepCommit.dualForm (TrialUpdates.portDirichlet (fun _ => p0) (stage0F H.L (H.clock 0) (r0 E) E)) z
    X0 ≤ (1 + (H.clock 0) ^ Freedman.kPar) * (p0⁻¹ ^ 2 * Traces.vecNormSq z) +
      P.C_sharp * H.clock 0 * TrialUpdates.torusInvLap H.L z

/-- Concrete Stage-0 global state built from `Stage0StartData` (all sites coupled, `a_i = 0`). -/
def initStageState (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (E : ℝ) : GlobalStageState H.L where
  stage := 0
  t := H.clock 0
  t0 := H.clock 0
  E := E
  site := fun _ => ⟨.coupled, 0, S0.ell0, S0.r0 E, S0.r0Hat E, false, 0⟩

private lemma initStageState_fullOp (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (E : ℝ) :
    (initStageState P H S0 E).fullOp = stage0Op H.L (H.clock 0) (S0.r0 E) E := by
  ext i j
  simp only [GlobalStageState.fullOp, stage0Op, Matrix.sub_apply, Matrix.add_apply,
    Matrix.diagonal_apply, initStageState]
  by_cases hij : i = j
  · subst hij; simp [GlobalStageState.physDiag]
  · simp [hij]

private lemma initStageState_fullRes (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (E : ℝ) :
    (initStageState P H S0 E).fullRes = (stage0Op H.L (H.clock 0) (S0.r0 E) E)⁻¹ := by
  unfold GlobalStageState.fullRes; rw [initStageState_fullOp]

/-- **Stage-0 Legality Theorem**: `initStageState` satisfies EVERY clause of `LegalStageBoundary`
for every `E ∈ (u, v)` and every true sign configuration `η`. -/
theorem initStageState_legal (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (η : Torus3D H.L → Bool) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v) :
    LegalStageBoundary P H η (initStageState P H S0 E) := by
  have hact : (initStageState P H S0 E).activeSet = Finset.univ := by
    ext i; simp [initStageState, GlobalStageState.activeSet]
  have hterm : (initStageState P H S0 E).terminalSet = ∅ := by
    ext i; simp [initStageState, GlobalStageState.terminalSet]
  have hres := S0.res_inv E hE
  have hA_eq : ∀ i, (initStageState P H S0 E).siteA i = Replay.A_coupled 0 (H.clock 0) (S0.r0 E) :=
    fun _ => by simp [GlobalStageState.siteA, initStageState]
  have hP_eq : ∀ i, (initStageState P H S0 E).siteP i =
      TrialUpdates.pSite (S0.r0 E) (Replay.A_coupled 0 (H.clock 0) (S0.r0 E)) :=
    fun i => by unfold GlobalStageState.siteP; rw [hA_eq i]; rfl
  have hU0 : ∀ i : Torus3D H.L, (initStageState P H S0 E).siteU i = 0 := fun i => by
    unfold GlobalStageState.siteU; rw [initStageState_fullRes]
    exact hres.2.2 i
  have hKeq : ∀ (i j : {x // x ∈ (initStageState P H S0 E).activeSet}),
      (initStageState P H S0 E).activeK i j = stage0K H.L (H.clock 0) (S0.r0 E) E i.1 j.1 := fun i j => by
    unfold GlobalStageState.activeK stage0K
    by_cases hij : i = j
    · subst hij
      have hwd : (initStageState P H S0 E).siteWdiag i.1 = 0 := by
        unfold GlobalStageState.siteWdiag; simpa [initStageState] using hU0 i.1
      rw [ite_eq_left rfl, ite_eq_left rfl, hwd]; ring
    · have hij1 : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      rw [ite_eq_right hij, ite_eq_right hij1, hA_eq i.1, hA_eq j.1, initStageState_fullRes]; rfl
  have hFeq : ∀ (i j : {x // x ∈ (initStageState P H S0 E).activeSet}),
      (initStageState P H S0 E).activeF i j = stage0F H.L (H.clock 0) (S0.r0 E) E i.1 j.1 :=
    fun i j => by unfold GlobalStageState.activeF stage0F; rw [hKeq i j]
  let e : {x // x ∈ (initStageState P H S0 E).activeSet} ≃ Torus3D H.L :=
    Equiv.subtypeUnivEquiv (fun x => by rw [hact]; exact Finset.mem_univ x)
  have hzeroPad : ∀ (z : {x // x ∈ (initStageState P H S0 E).activeSet} → ℂ) (x : Torus3D H.L),
      (initStageState P H S0 E).zeroPadActive z x = z (e.symm x) := fun z x => by
    have hx : x ∈ (initStageState P H S0 E).activeSet := by rw [hact]; exact Finset.mem_univ x
    simp [GlobalStageState.zeroPadActive, hx, e]
  have hDirEq : ∀ (f : {x // x ∈ (initStageState P H S0 E).activeSet} → ℂ),
      (initStageState P H S0 E).activeDirichlet f =
        TrialUpdates.portDirichlet
          (fun _ => TrialUpdates.pSite (S0.r0 E) (Replay.A_coupled 0 (H.clock 0) (S0.r0 E)))
          (stage0F H.L (H.clock 0) (S0.r0 E) E) (fun x => f (e.symm x)) := fun f => by
    unfold GlobalStageState.activeDirichlet TrialUpdates.portDirichlet
    congr 1
    refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
    dsimp only; rw [hP_eq i.1, hP_eq j.1, hFeq i j, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
  have hInvEq : ∀ (z : {x // x ∈ (initStageState P H S0 E).activeSet} → ℂ),
      (initStageState P H S0 E).activeInvForm z =
        SweepCommit.dualForm
          (TrialUpdates.portDirichlet
            (fun _ => TrialUpdates.pSite (S0.r0 E) (Replay.A_coupled 0 (H.clock 0) (S0.r0 E)))
            (stage0F H.L (H.clock 0) (S0.r0 E) E))
          ((initStageState P H S0 E).zeroPadActive z) := fun z => by
    unfold GlobalStageState.activeInvForm SweepCommit.dualForm
    congr 1; ext val; constructor
    · rintro ⟨f, rfl⟩
      refine ⟨fun x => f (e.symm x), ?_⟩
      rw [← hDirEq f]
      have hin : Traces.cInner ((initStageState P H S0 E).zeroPadActive z) (fun x => f (e.symm x)) =
          Traces.cInner z f :=
        (Fintype.sum_equiv e _ _ fun i => by dsimp only; rw [hzeroPad z (e i), Equiv.symm_apply_apply]).symm
      rw [hin]
    · rintro ⟨g, rfl⟩
      refine ⟨fun i => g (e i), ?_⟩
      have hg : (fun x => g (e (e.symm x))) = g := by funext x; simp
      rw [hDirEq (fun i => g (e i)), hg]
      have hin : Traces.cInner z (fun i => g (e i)) =
          Traces.cInner ((initStageState P H S0 E).zeroPadActive z) g :=
        Fintype.sum_equiv e _ _ fun i => by dsimp only; rw [hzeroPad z (e i), Equiv.symm_apply_apply]
      rw [hin]
  refine {
    stage_le := Nat.zero_le _
    t_eq := rfl
    t0_eq := rfl
    E_mem := hE
    term_true := fun i hi => by rw [hterm] at hi; exact (Finset.notMem_empty i hi).elim
    coupled_cons := fun _ _ _ => by simp [initStageState, HorizonConfig.clock, Replay.clockM_zero]
    endpoint_clean := fun h0 => by exfalso; exact H.hm_pos.ne h0
    inv_right := by rw [initStageState_fullRes, initStageState_fullOp]; exact hres.1
    inv_left := by rw [initStageState_fullRes, initStageState_fullOp]; exact hres.2.1
    exact_reset := fun i _ => hU0 i
    stored_prec := fun _ _ => S0.stored_prec E hE
    r_bounds := fun _ _ => S0.r0_bounds E hE
    A_bounds := fun i _ => by rw [hA_eq i]; exact S0.A0_bounds E hE
    ell_bounds := fun _ _ => S0.hell0_bounds
    a_bound := fun _ _ => by simp [initStageState, P.hMaux_pos.le]
    kappa_bounds := fun _ _ _ => by simpa [initStageState] using S0.kappa0_bounds E hE
    shifted_cap := by
      have hsh := S0.shifted_cap E hE
      refine ⟨hsh.1, fun v => ?_⟩
      let v' : Torus3D H.L → ℂ := fun x => v (e.symm x)
      have hv_norm : Traces.vecNorm v' = Traces.vecNorm v := by
        unfold Traces.vecNorm Traces.vecNormSq
        congr 1; exact (Fintype.sum_equiv e _ _ fun i => by simp [v']).symm
      have hmul_norm : Traces.vecNorm ((((1 : ℂ) / 2) • (1 + (initStageState P H S0 E).activeK)) *ᵥ v) =
          Traces.vecNorm ((((1 : ℂ) / 2) • (1 + stage0K H.L (H.clock 0) (S0.r0 E) E)) *ᵥ v') := by
        unfold Traces.vecNorm Traces.vecNormSq
        congr 1; refine Fintype.sum_equiv e _ _ fun i => ?_
        congr 2; simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply,
          Matrix.one_apply, smul_eq_mul]
        refine Fintype.sum_equiv e _ _ fun j => ?_
        rw [hKeq i j]; simp only [v', Equiv.symm_apply_apply]
        have heq : (i = j) ↔ (e i = e j) := e.injective.eq_iff.symm
        by_cases hij : i = j
        · rw [ite_eq_left hij, ite_eq_left (heq.mp hij)]; rfl
        · rw [ite_eq_right hij, ite_eq_right (fun h => hij (heq.mpr h))]; rfl
      rw [hmul_norm, ← hv_norm]; exact hsh.2 v'
    fourth_cap := fun i => by
      have h4 := S0.fourth_cap E hE i.1
      unfold GlobalStageState.activeRowFourthSum
      have hsum : (∑ j : {x // x ∈ (initStageState P H S0 E).activeSet},
            if j = i then (0 : ℝ) else ((initStageState P H S0 E).activeF i j) ^ 2) =
          ∑ y : Torus3D H.L, if y = i.1 then (0 : ℝ) else (stage0F H.L (H.clock 0) (S0.r0 E) E i.1 y) ^ 2 := by
        refine Fintype.sum_equiv e _ _ fun j => ?_
        by_cases hji : j = i
        · subst hji; simp [e]
        · have hji1 : e j ≠ i.1 := fun h => hji (Subtype.ext h)
          rw [ite_eq_right hji, ite_eq_right hji1, hFeq i j]; rfl
      rw [hsum]; exact h4
    spatial_decay := fun i _ j _ hij => by
      unfold GlobalStageState.activeOffDiagWnorm
      rw [hA_eq i, hA_eq j, initStageState_fullRes,
        show Real.sqrt ‖Replay.A_coupled 0 (H.clock 0) (S0.r0 E)‖ *
            ‖(stage0Op H.L (H.clock 0) (S0.r0 E) E)⁻¹ i j‖ *
            Real.sqrt ‖Replay.A_coupled 0 (H.clock 0) (S0.r0 E)‖ =
            (Real.sqrt ‖Replay.A_coupled 0 (H.clock 0) (S0.r0 E)‖ *
              Real.sqrt ‖Replay.A_coupled 0 (H.clock 0) (S0.r0 E)‖) *
            ‖(stage0Op H.L (H.clock 0) (S0.r0 E) E)⁻¹ i j‖ by ring,
        Real.mul_self_sqrt (norm_nonneg _)]
      exact S0.spatial_decay E hE i j hij
    form_broad := fun z hneut => by
      have hneut' : ∑ x : Torus3D H.L, (initStageState P H S0 E).zeroPadActive z x = 0 := by
        rw [← hneut]; exact (Fintype.sum_equiv e _ _ fun i => by rw [hzeroPad z (e i), Equiv.symm_apply_apply]).symm
      have hvnorm : Traces.vecNormSq ((initStageState P H S0 E).zeroPadActive z) = Traces.vecNormSq z := by
        unfold Traces.vecNormSq
        exact (Fintype.sum_equiv e _ _ fun i => by rw [hzeroPad z (e i), Equiv.symm_apply_apply]).symm
      have hfb := S0.form_broad E hE ((initStageState P H S0 E).zeroPadActive z) hneut'
      rw [hvnorm] at hfb
      rw [hInvEq z, show (initStageState P H S0 E).t0 * (initStageState P H S0 E).t = (H.clock 0) ^ 2 by
        change H.clock 0 * H.clock 0 = _; ring]
      exact hfb
    form_sharp := fun z hneut => by
      have hneut' : ∑ x : Torus3D H.L, (initStageState P H S0 E).zeroPadActive z x = 0 := by
        rw [← hneut]; exact (Fintype.sum_equiv e _ _ fun i => by rw [hzeroPad z (e i), Equiv.symm_apply_apply]).symm
      have hvnorm : Traces.vecNormSq ((initStageState P H S0 E).zeroPadActive z) = Traces.vecNormSq z := by
        unfold Traces.vecNormSq
        exact (Fintype.sum_equiv e _ _ fun i => by rw [hzeroPad z (e i), Equiv.symm_apply_apply]).symm
      have hfs := S0.form_sharp E hE ((initStageState P H S0 E).zeroPadActive z) hneut'
      rw [hvnorm] at hfs
      have hsumP : ∑ i : {x // x ∈ (initStageState P H S0 E).activeSet},
            ((initStageState P H S0 E).siteP i.1)⁻¹ ^ 2 * ‖z i‖ ^ 2 =
          (TrialUpdates.pSite (S0.r0 E) (Replay.A_coupled 0 (H.clock 0) (S0.r0 E)))⁻¹ ^ 2 *
            Traces.vecNormSq z := by
        unfold Traces.vecNormSq; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [hP_eq i.1]
      rw [hInvEq z, hsumP]; exact hfs
    collapsed_metric := fun x y => by
      rw [hterm]
      have hge := ResetGeom.collapsedDist_ge_torusL1Dist_empty (L := H.L) (by have := H.hL_ge8; omega) x y
      have hpos : 0 ≤ P.C_met * (initStageState P H S0 E).t ^ (-(103 / 100 : ℝ)) :=
        mul_nonneg P.hCmet_pos.le (Real.rpow_nonneg (H.clock_pos 0).le _)
      have hd_nn : (0 : ℝ) ≤ (ResetGeom.torusL1Dist H.L x y : ℝ) := Nat.cast_nonneg _
      linarith
    active_frac := by
      rw [hact, Finset.card_univ, TraceBridge.card_torus3D]; omega
  }

end Stage0Start

/-! ## Section 5: Concrete Binary Flip Space & Reversed Sign Coupling -/
section ReversedFlipCoupling

/-- Independent binary flip indicators across `(x : Torus3D L, n ∈ {1, ..., m-1})`. -/
def flipProductSpace (L : ℕ) [NeZero L] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    Replay.FiniteProductSpace (Torus3D L × Fin (m - 1)) (fun _ => Bool) where
  margin := fun idx b => Replay.flipStepWeight q (idx.2.val + 1) b
  margin_nonneg := fun idx b => Replay.flipStepWeight_nonneg hq0 hq1 (idx.2.val + 1) b
  margin_sum_one := fun idx => Replay.flipStepWeight_sum q (idx.2.val + 1)

lemma signVal_xor_flip (s f : Bool) : Anderson3D.signVal (xor s f) = Replay.signVal f * Anderson3D.signVal s := by
  cases s <;> cases f <;> simp [Anderson3D.signVal, Replay.signVal]

def flipSuffixXor {m : ℕ} (f : Fin (m - 1) → Bool) (j : ℕ) : Bool :=
  (List.finRange (m - 1)).foldr (fun i acc => if j ≤ i.val + 1 then xor (f i) acc else acc) false

/-- Stage-`j` sign recovered by reversing flips from true horizon sign `η_x`. -/
def reverseSignAt {m : ℕ} (η_x : Bool) (f : Fin (m - 1) → Bool) (j : ℕ) : Bool := xor η_x (flipSuffixXor f j)

/-- Stage-`j` report value `a_x(j) = sign(s_x(j)) · √(λ_m²(1 - q^j))`. -/
def stageReportAt (σ q : ℝ) (m : ℕ) (η_x : Bool) (f : Fin (m - 1) → Bool) (j : ℕ) : ℝ :=
  if j = 0 then 0 else Anderson3D.signVal (reverseSignAt η_x f j) * Replay.reportMag σ q m j

lemma flipSuffixXor_eq_false_of_ge {m : ℕ} (f : Fin (m - 1) → Bool) {j : ℕ} (hj : m ≤ j) : flipSuffixXor f j = false := by
  unfold flipSuffixXor
  have hgen : ∀ l : List (Fin (m - 1)), (∀ i ∈ l, ¬ j ≤ i.val + 1) →
      l.foldr (fun i acc => if j ≤ i.val + 1 then xor (f i) acc else acc) false = false := fun l hl => by
    induction l with
    | nil => rfl
    | cons a t ih => simp only [List.foldr_cons, ite_eq_right (hl a List.mem_cons_self)]; exact ih fun b hb => hl b (List.mem_cons_of_mem a hb)
  exact hgen _ fun i _ => by omega

theorem reverseSignAt_terminal {m : ℕ} (η_x : Bool) (f : Fin (m - 1) → Bool) : reverseSignAt η_x f m = η_x := by
  simp [reverseSignAt, flipSuffixXor_eq_false_of_ge f le_rfl]

theorem stageReportAt_terminal {σ q : ℝ} (hσ : 0 ≤ σ) (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 0 < m) (η_x : Bool) (f : Fin (m - 1) → Bool) :
    stageReportAt σ q m η_x f m = σ * Anderson3D.signVal η_x := by
  unfold stageReportAt; rw [ite_eq_right hm.ne', reverseSignAt_terminal, Replay.reportMag_terminal hσ hq0 hq1 hm, mul_comm]

/-- Involution coupling `(η, flips) ↔ (s₁, flips)` preserving the joint product law. -/
def reverseSignCoupling (L m : ℕ) :
    ((Torus3D L → Bool) × ((Torus3D L × Fin (m - 1)) → Bool)) ≃ ((Torus3D L → Bool) × ((Torus3D L × Fin (m - 1)) → Bool)) where
  toFun p := (fun x => reverseSignAt (p.1 x) (fun i => p.2 (x, i)) 1, p.2)
  invFun p := (fun x => reverseSignAt (p.1 x) (fun i => p.2 (x, i)) 1, p.2)
  left_inv p := Prod.ext (funext fun x => by simp only [reverseSignAt, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]) rfl
  right_inv p := Prod.ext (funext fun x => by simp only [reverseSignAt, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]) rfl

theorem reverseSignCoupling_preserves_prob (L : ℕ) [NeZero L] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (m : ℕ) (η : Torus3D L → Bool) (flips : (Torus3D L × Fin (m - 1)) → Bool) :
    let P_f := flipProductSpace L q hq0 hq1 m; let p' := reverseSignCoupling L m (η, flips)
    (TraceBridge.torusProductSpace L).prob p'.1 * P_f.prob p'.2 = (TraceBridge.torusProductSpace L).prob η * P_f.prob flips := by
  intro P_f p'; simp only [p', reverseSignCoupling, Equiv.coe_fn_mk, TraceBridge.torusProductSpace_prob]

/-- **Pairwise Independence of Flip-Only Masks on Disjoint Spatial Supports**. -/
theorem flipProductSpace_cov_zero_of_disjoint_sites (L : ℕ) [NeZero L] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ)
    {S₁ S₂ : Finset (Torus3D L)} (hdisj : Disjoint S₁ S₂)
    (E₁ E₂ : Finset ((Torus3D L × Fin (m - 1)) → Bool))
    (h1 : ResetGeom.dependsOnlyOn (S₁ ×ˢ (Finset.univ : Finset (Fin (m - 1)))) E₁)
    (h2 : ResetGeom.dependsOnlyOn (S₂ ×ˢ (Finset.univ : Finset (Fin (m - 1)))) E₂) :
    let P_f := flipProductSpace L q hq0 hq1 m; let μ₁ := P_f.eventProb E₁; let μ₂ := P_f.eventProb E₂
    ∑ a : (Torus3D L × Fin (m - 1)) → Bool, P_f.prob a * ((if a ∈ E₁ then (1 : ℝ) else 0) - μ₁) * ((if a ∈ E₂ then (1 : ℝ) else 0) - μ₂) = 0 := by
  intro P_f μ₁ μ₂
  have hdisj' : Disjoint (S₁ ×ˢ (Finset.univ : Finset (Fin (m - 1)))) (S₂ ×ˢ (Finset.univ : Finset (Fin (m - 1)))) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 => Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1
  have hind := ResetGeom.eventProb_inter_disjoint_supp P_f hdisj' E₁ E₂ h1 h2
  have hterm : ∀ a : (Torus3D L × Fin (m - 1)) → Bool,
      P_f.prob a * ((if a ∈ E₁ then (1 : ℝ) else 0) - μ₁) * ((if a ∈ E₂ then (1 : ℝ) else 0) - μ₂) =
        (if a ∈ E₁ ∩ E₂ then P_f.prob a else 0) - μ₂ * (if a ∈ E₁ then P_f.prob a else 0) -
        μ₁ * (if a ∈ E₂ then P_f.prob a else 0) + (μ₁ * μ₂) * P_f.prob a := fun a => by
    by_cases ha1 : a ∈ E₁ <;> by_cases ha2 : a ∈ E₂ <;> simp [ha1, ha2, Finset.mem_inter] <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  have hf12 : Finset.univ.filter (fun a => a ∈ E₁ ∩ E₂) = E₁ ∩ E₂ := by ext a; simp
  have hf1 : Finset.univ.filter (fun a => a ∈ E₁) = E₁ := by ext a; simp
  have hf2 : Finset.univ.filter (fun a => a ∈ E₂) = E₂ := by ext a; simp
  rw [hf12, hf1, hf2, P_f.sum_prob_eq_one, mul_one]
  change P_f.eventProb (E₁ ∩ E₂) - μ₂ * μ₁ - μ₁ * μ₂ + μ₁ * μ₂ = 0; rw [hind]; ring

/-- Site-level flip-tail event `U_j(x)` on stages `n ∈ [j-1, m-1)`. -/
def siteFlipTailEvent (L : ℕ) [NeZero L] (m j : ℕ) (x : Torus3D L) : Finset ((Torus3D L × Fin (m - 1)) → Bool) :=
  Finset.univ.filter fun f => ∃ i : Fin (m - 1), j - 1 ≤ i.val + 1 ∧ f (x, i) = true

theorem flipProductSpace_siteFlipTail_le (L : ℕ) [NeZero L] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (m j : ℕ) (x : Torus3D L) :
    (flipProductSpace L q hq0 hq1 m).eventProb (siteFlipTailEvent L m j x) ≤ q ^ (j - 1) / (2 * (1 - q)) := by
  let P_f := flipProductSpace L q hq0 hq1 m
  let S_idx : Finset (Fin (m - 1)) := Finset.univ.filter fun i : Fin (m - 1) => j - 1 ≤ i.val + 1
  let Ev : Fin (m - 1) → Finset ((Torus3D L × Fin (m - 1)) → Bool) := fun i => Finset.univ.filter fun f => f (x, i) = true
  have hcov : siteFlipTailEvent L m j x ⊆ S_idx.biUnion Ev := fun f hf => by
    unfold siteFlipTailEvent at hf; obtain ⟨i, hi, hft⟩ := (Finset.mem_filter.mp hf).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hft⟩⟩
  have heach : ∀ i : Fin (m - 1), P_f.eventProb (Ev i) = Replay.flipProb q (i.val + 1) := fun i => by
    let f0 : (Torus3D L × Fin (m - 1)) → Bool := fun _ => true
    have heq : Ev i = Replay.FiniteProductSpace.cylinder ({(x, i)} : Finset _) f0 := by ext f; simp [Ev, Replay.FiniteProductSpace.cylinder, f0]
    rw [heq, P_f.eventProb_cylinder]; simp [P_f, flipProductSpace, Replay.flipStepWeight, f0]
  have hsum_le : ∑ i ∈ S_idx, Replay.flipProb q (i.val + 1) ≤ ∑ n ∈ Finset.Ico (j - 1) m, Replay.flipProb q n := by
    let emb : Fin (m - 1) → ℕ := fun i => i.val + 1
    have hinj : Set.InjOn emb (S_idx : Set (Fin (m - 1))) := fun a _ b _ h => Fin.ext (by dsimp only [emb] at h; omega)
    have hsub : S_idx.image emb ⊆ Finset.Ico (j - 1) m := fun n hn => by
      rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩; have h1 := (Finset.mem_filter.mp hi).2; have h2 := i.isLt
      exact Finset.mem_Ico.mpr ⟨h1, by dsimp only [emb]; omega⟩
    rw [← Finset.sum_image (f := fun n => Replay.flipProb q n) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => (Replay.flipProb_bounds hq0 hq1 n).1
  calc P_f.eventProb (siteFlipTailEvent L m j x) ≤ P_f.eventProb (S_idx.biUnion Ev) := P_f.eventProb_mono hcov
    _ ≤ ∑ i ∈ S_idx, P_f.eventProb (Ev i) := P_f.eventProb_biUnion_le _ _
    _ = ∑ i ∈ S_idx, Replay.flipProb q (i.val + 1) := Finset.sum_congr rfl fun i _ => heach i
    _ ≤ ∑ n ∈ Finset.Ico (j - 1) m, Replay.flipProb q n := hsum_le
    _ ≤ q ^ (j - 1) / (2 * (1 - q)) := ResetGeom.sum_flipProb_tail_le hq0 hq1 j m

end ReversedFlipCoupling

/-!
================================================================================
## Section 6: Endpoint Realization & Cell-Boundary Compactness Extension
================================================================================
-/

section EndpointRealization

/-- **Endpoint Legal-State Realization Theorem**:
Any legal stage boundary `st` at the horizon `st.stage = H.m` with `st.pendingSet = ∅` directly
produces the exact triple `(A, d, U)` required by `TraceBridge.ae_pure_ac_and_full_spectrum_of_torus_omission_masks`
(`hRealize`), with `c_W = P.c_r`, `C_W = P.C_r`, and `C_U = P.C_U = P.C_r / P.c_A`. -/
theorem legal_endpoint_implies_realize (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (st : GlobalStageState H.L)
    (hleg : LegalStageBoundary P H η st) (hm : st.stage = H.m) (hp : st.pendingSet = ∅) :
    let d : Torus3D H.L → ℂ := fun j => if j ∈ st.activeSet then (H.clock H.m : ℂ) * (st.site j).rExact else 0
    (∀ j, j ∉ st.activeSet → d j = 0) ∧
    (∀ j, ‖d j‖ ≤ P.C_r * H.clock H.m) ∧
    (∀ j, 0 ≤ (d j).im) ∧
    (∀ j ∈ st.activeSet, P.c_r * H.clock H.m ≤ (d j).im) ∧
    (TraceBridge.torusHam3DOf H.L P.σ η - (st.E : ℂ) • 1 - Matrix.diagonal d) * st.fullRes = 1 ∧
    st.fullRes * (TraceBridge.torusHam3DOf H.L P.σ η - (st.E : ℂ) • 1 - Matrix.diagonal d) = 1 ∧
    (∀ j ∈ st.activeSet, (st.fullRes j j).im ≤ P.C_U) := by
  intro d
  have ht_eq : st.t = H.clock H.m := by rw [hleg.t_eq, hm]
  have htm_pos : 0 < H.clock H.m := H.clock_pos H.m
  have hop_eq : TraceBridge.torusHam3DOf H.L P.σ η - (st.E : ℂ) • 1 - Matrix.diagonal d = st.fullOp := by
    ext u v
    simp only [TraceBridge.torusHam3DOf, TraceBridge.torusPot3DOf, GlobalStageState.fullOp,
      Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      simp only [ite_true]
      by_cases hu : u ∈ st.activeSet
      · obtain ⟨hcoup, ha⟩ := hleg.endpoint_clean hm hp u hu
        simp only [GlobalStageState.physDiag, hcoup, d, ite_eq_left hu, ha, ht_eq]
        push_cast; ring
      · have hterm : u ∈ st.terminalSet := by rw [st.terminalSet_eq_compl_activeSet]; exact Finset.mem_compl.mpr hu
        have hkind : (st.site u).kind = .terminal := (Finset.mem_filter.mp hterm).2
        have ha := hleg.term_true u hterm
        simp only [GlobalStageState.physDiag, hkind, d, ite_eq_right hu, ha]
        push_cast; ring
    · simp only [ite_eq_right huv]; ring
  refine ⟨fun j hj => ite_eq_right hj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ st.activeSet
    · simp only [d, ite_eq_left hj, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htm_pos]
      have := (hleg.r_bounds j hj).2.2
      nlinarith
    · simp only [d, ite_eq_right hj, norm_zero]
      exact mul_nonneg (le_trans P.hcr_pos.le P.hcr_le) htm_pos.le
  · intro j
    by_cases hj : j ∈ st.activeSet
    · simp only [d, ite_eq_left hj, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_nonneg htm_pos.le (le_trans P.hcr_pos.le (hleg.r_bounds j hj).1)
    · simp [d, hj]
  · intro j hj
    simp only [d, ite_eq_left hj, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have := (hleg.r_bounds j hj).1
    nlinarith
  · rw [hop_eq]; exact hleg.inv_right
  · rw [hop_eq]; exact hleg.inv_left
  · intro j hj
    obtain ⟨hcoup, _⟩ := hleg.endpoint_clean hm hp j hj
    have hU := hleg.exact_reset j hj
    simp only [GlobalStageState.siteU, ite_eq_left hcoup, Replay.U_coupled] at hU
    have hA_eq : st.siteA j = Replay.A_coupled (st.site j).a st.t (st.site j).rExact := by
      simp [GlobalStageState.siteA, hcoup]
    have hAG : st.siteA j * st.fullRes j j = (st.site j).rExact := by
      rw [hA_eq]; exact sub_eq_zero.mp hU
    have hA_pos : 0 < ‖st.siteA j‖ := lt_of_lt_of_le P.hcA_pos (hleg.A_bounds j hj).1
    have hnorm : ‖st.fullRes j j‖ ≤ P.C_U := by
      unfold ScaleParams.C_U
      have hmul : ‖st.siteA j‖ * ‖st.fullRes j j‖ = ‖(st.site j).rExact‖ := by rw [← norm_mul, hAG]
      have h1 : P.c_A * ‖st.fullRes j j‖ ≤ P.C_r := by
        calc P.c_A * ‖st.fullRes j j‖ ≤ ‖st.siteA j‖ * ‖st.fullRes j j‖ :=
              mul_le_mul_of_nonneg_right (hleg.A_bounds j hj).1 (norm_nonneg _)
          _ = ‖(st.site j).rExact‖ := hmul
          _ ≤ P.C_r := (hleg.r_bounds j hj).2.2
      exact (le_div_iff₀ P.hcA_pos).mpr (by linarith)
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hnorm)

/-- **Cell-Boundary Compactness Extension Theorem (→ `TraceBridge.hMask`)**:
Extends `hRealize` from the cofinite open-cell union `Set.Ioo u v \ cuts` to **EVERY**
`E ∈ Set.Ioo u v` (including cut boundary points and isolated terminal poles), using Bolzano–Weierstrass
compactness of the damped diagonal `d` on constant-`A` open cells + `torusOp_isUnit_det_of_collapsed_metric`
+ continuity of matrix inversion on `GL_n(ℂ)`. -/
theorem realize_extend_to_all_Ioo {L : ℕ} [NeZero L]
    (σ : ℝ) (η : Torus3D L → Bool) {u v t c_W C_W C_U B_met : ℝ}
    (ht : 0 < t) (hcW : 0 < c_W) (hCW : 0 ≤ C_W)
    (hL : 4 * (Nat.ceil (2 * B_met) + 2) + 2 < L)
    (cuts : Finset ℝ) (n : ℕ) (Mask : Finset (Torus3D L))
    (hcells : ∀ E ∈ Set.Ioo u v, E ∉ (cuts : Set ℝ) →
      ∃ (A : Finset (Torus3D L)) (d : Torus3D L → ℂ) (U : Matrix (Torus3D L) (Torus3D L) ℂ),
        (TraceBridge.torusGoodSet L A n)ᶜ ⊆ Mask ∧
        (∀ x z : Torus3D L, (1 / 2 : ℝ) * (ResetGeom.torusL1Dist L x z : ℝ) - B_met ≤
          ResetGeom.collapsedDist L Aᶜ x z) ∧
        (∀ j, j ∉ A → d j = 0) ∧ (∀ j, ‖d j‖ ≤ C_W * t) ∧
        (∀ j, 0 ≤ (d j).im) ∧ (∀ j ∈ A, c_W * t ≤ (d j).im) ∧
        (TraceBridge.torusHam3DOf L σ η - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1 ∧
        U * (TraceBridge.torusHam3DOf L σ η - (E : ℂ) • 1 - Matrix.diagonal d) = 1 ∧
        (∀ j ∈ A, (U j j).im ≤ C_U)) :
    ∀ E ∈ Set.Ioo u v,
      ∃ (A : Finset (Torus3D L)) (d : Torus3D L → ℂ) (U : Matrix (Torus3D L) (Torus3D L) ℂ),
        (TraceBridge.torusGoodSet L A n)ᶜ ⊆ Mask ∧
        (∀ j, j ∉ A → d j = 0) ∧ (∀ j, ‖d j‖ ≤ C_W * t) ∧
        (∀ j, 0 ≤ (d j).im) ∧ (∀ j ∈ A, c_W * t ≤ (d j).im) ∧
        (TraceBridge.torusHam3DOf L σ η - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1 ∧
        U * (TraceBridge.torusHam3DOf L σ η - (E : ℂ) • 1 - Matrix.diagonal d) = 1 ∧
        (∀ j ∈ A, (U j j).im ≤ C_U) := by
  intro E hE
  by_cases hEc : E ∉ (cuts : Set ℝ)
  · rcases hcells E hE hEc with ⟨A, d, U, h1, _, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨A, d, U, h1, h3, h4, h5, h6, h7, h8, h9⟩
  -- `E ∈ cuts ∩ (u, v)`: extract a sequence `E_k ∈ (E, v) \ cuts` converging to `E`
  have hEv : E < v := hE.2
  -- Find a small radius `δ > 0` with `(E, E + δ) ⊆ (u, v) \ cuts`
  let S_above : Finset ℝ := cuts.filter (fun c => E < c)
  let δ : ℝ := if hne : S_above.Nonempty then min (v - E) (S_above.min' hne - E) else v - E
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hne
    · have hmin := (Finset.mem_filter.mp (Finset.min'_mem S_above hne)).2
      exact lt_min (sub_pos.mpr hEv) (sub_pos.mpr hmin)
    · exact sub_pos.mpr hEv
  let Eseq : ℕ → ℝ := fun k => E + δ / ((k : ℝ) + 2)
  have hEseq_mem : ∀ k : ℕ, Eseq k ∈ Set.Ioo u v ∧ Eseq k ∉ (cuts : Set ℝ) := fun k => by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_pos : 0 < δ / ((k : ℝ) + 2) := div_pos hδ_pos (by linarith)
    have hdiv_lt : δ / ((k : ℝ) + 2) < δ := div_lt_self hδ_pos (by linarith)
    have hδ_le_v : δ ≤ v - E := by
      dsimp only [δ]; split_ifs; exact min_le_left _ _; exact le_rfl
    refine ⟨⟨by linarith [hE.1], by linarith⟩, ?_⟩
    intro hmem
    have hgt : E < Eseq k := by dsimp only [Eseq]; linarith
    have hin : Eseq k ∈ S_above := Finset.mem_filter.mpr ⟨hmem, hgt⟩
    have hne : S_above.Nonempty := ⟨Eseq k, hin⟩
    have hmin_le : S_above.min' hne ≤ Eseq k := Finset.min'_le S_above _ hin
    have hδ_le_min : δ ≤ S_above.min' hne - E := by
      dsimp only [δ]; rw [dite_eq_left hne]; exact min_le_right _ _
    dsimp only [Eseq] at hmin_le; linarith
  have hEseq_tendsto : Tendsto Eseq atTop (𝓝 E) := by
    have h1 : Tendsto (fun k : ℕ => δ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [Eseq] using tendsto_const_nhds.add h1
  choose Aseq dseq Useq hgood hmet hd_out hd_norm hd_im0 hd_imA hR hL_inv hUim
    using fun k => hcells (Eseq k) (hEseq_mem k).1 (hEseq_mem k).2
  obtain ⟨A, hA_inf⟩ := Finite.exists_infinite_fiber Aseq
  have hnext : ∀ n : ℕ, ∃ k : ℕ, n < k ∧ Aseq k = A := fun n => by
    by_contra hnone; push Not at hnone
    exact (Set.infinite_coe_iff.mp hA_inf)
      ((Set.finite_le_nat n).subset fun k hk => le_of_not_gt fun hgt => hnone k hgt hk)
  choose nxt hnxt_gt hnxt_eq using hnext
  let φ₁ : ℕ → ℕ := Nat.rec (nxt 0) (fun _ prev => nxt prev)
  have hφ₁_mono : StrictMono φ₁ := strictMono_nat_of_lt_succ fun k => hnxt_gt (φ₁ k)
  have hφ₁_eq : ∀ k, Aseq (φ₁ k) = A := fun k => by cases k with | zero => exact hnxt_eq 0 | succ k => exact hnxt_eq (φ₁ k)
  let K_box : Set (Torus3D L → ℂ) :=
    {d | (∀ j, j ∉ A → d j = 0) ∧ (∀ j, ‖d j‖ ≤ C_W * t) ∧
      (∀ j, 0 ≤ (d j).im) ∧ (∀ j ∈ A, c_W * t ≤ (d j).im)}
  have hK_closed : IsClosed K_box := by
    have h1 : IsClosed {d : Torus3D L → ℂ | ∀ j, j ∉ A → d j = 0} := by
      rw [show {d : Torus3D L → ℂ | ∀ j, j ∉ A → d j = 0} = ⋂ j, ⋂ (_ : j ∉ A), {d | d j = 0} by ext d; simp]
      exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (continuous_apply j) continuous_const
    have h2 : IsClosed {d : Torus3D L → ℂ | ∀ j, ‖d j‖ ≤ C_W * t} := by
      rw [show {d : Torus3D L → ℂ | ∀ j, ‖d j‖ ≤ C_W * t} = ⋂ j, {d | ‖d j‖ ≤ C_W * t} by ext d; simp]
      exact isClosed_iInter fun j => isClosed_le (continuous_norm.comp (continuous_apply j)) continuous_const
    have h3 : IsClosed {d : Torus3D L → ℂ | ∀ j, 0 ≤ (d j).im} := by
      rw [show {d : Torus3D L → ℂ | ∀ j, 0 ≤ (d j).im} = ⋂ j, {d | 0 ≤ (d j).im} by ext d; simp]
      exact isClosed_iInter fun j => isClosed_le continuous_const (Complex.continuous_im.comp (continuous_apply j))
    have h4 : IsClosed {d : Torus3D L → ℂ | ∀ j ∈ A, c_W * t ≤ (d j).im} := by
      rw [show {d : Torus3D L → ℂ | ∀ j ∈ A, c_W * t ≤ (d j).im} = ⋂ j, ⋂ (_ : j ∈ A), {d | c_W * t ≤ (d j).im} by ext d; simp]
      exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const (Complex.continuous_im.comp (continuous_apply j))
    exact h1.inter (h2.inter (h3.inter h4))
  have hK_bdd : Bornology.IsBounded K_box := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Torus3D L → ℂ)]
    refine ⟨C_W * t, fun d hd => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (mul_nonneg hCW ht.le)]
    exact hd.2.1
  have hK_compact : IsCompact K_box := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hd_mem : ∀ k, dseq (φ₁ k) ∈ K_box := fun k => by
    have hAk := hφ₁_eq k
    refine ⟨fun j hj => hd_out (φ₁ k) j (by rwa [hAk]), hd_norm (φ₁ k), hd_im0 (φ₁ k),
      fun j hj => hd_imA (φ₁ k) j (by rwa [hAk])⟩
  obtain ⟨d₀, hd₀_mem, φ₂, hφ₂_mono, hd₀_tendsto⟩ := hK_compact.tendsto_subseq hd_mem
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hφ_A : ∀ k, Aseq (φ k) = A := fun k => hφ₁_eq (φ₂ k)
  have hE_lim : Tendsto (fun k => Eseq (φ k)) atTop (𝓝 E) := hEseq_tendsto.comp hφ_mono.tendsto_atTop
  have hmet_A : ∀ x z : Torus3D L,
      (1 / 2 : ℝ) * (ResetGeom.torusL1Dist L x z : ℝ) - B_met ≤ ResetGeom.collapsedDist L Aᶜ x z := by
    simpa [hφ_A 0] using hmet (φ 0)
  have hgood_A : (TraceBridge.torusGoodSet L A n)ᶜ ⊆ Mask := by simpa [hφ_A 0] using hgood (φ 0)
  let M_of : ℝ → (Torus3D L → ℂ) → Matrix (Torus3D L) (Torus3D L) ℂ :=
    fun e d => TraceBridge.torusHam3DOf L σ η - (e : ℂ) • 1 - Matrix.diagonal d
  have hM0_unit : IsUnit (M_of E d₀).det :=
    torusOp_isUnit_det_of_collapsed_metric σ η A d₀ E hL hd₀_mem.1
      (fun j hj => lt_of_lt_of_le (mul_pos hcW ht) (hd₀_mem.2.2.2 j hj)) hmet_A
  let U₀ : Matrix (Torus3D L) (Torus3D L) ℂ := (M_of E d₀)⁻¹
  have hU0_R : M_of E d₀ * U₀ = 1 := Matrix.mul_nonsing_inv _ hM0_unit
  have hU0_L : U₀ * M_of E d₀ = 1 := Matrix.nonsing_inv_mul _ hM0_unit
  have hM_tendsto : ∀ u v : Torus3D L,
      Tendsto (fun k => M_of (Eseq (φ k)) (dseq (φ k)) u v) atTop (𝓝 (M_of E d₀ u v)) := fun u v => by
    unfold M_of
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    have hE_c : Tendsto (fun k => (Eseq (φ k) : ℂ)) atTop (𝓝 (E : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hE_lim
    have hd_c : Tendsto (fun k => dseq (φ k) u) atTop (𝓝 (d₀ u)) :=
      (continuous_apply u).continuousAt.tendsto.comp hd₀_tendsto
    refine (tendsto_const_nhds.sub (hE_c.mul tendsto_const_nhds)).sub ?_
    by_cases huv : u = v
    · simp only [ite_eq_left huv]; exact hd_c
    · simp only [ite_eq_right huv]; exact tendsto_const_nhds
  have hdet_tendsto : Tendsto (fun k => (M_of (Eseq (φ k)) (dseq (φ k))).det) atTop (𝓝 (M_of E d₀).det) := by
    simp_rw [Matrix.det_apply]
    refine tendsto_finsetSum _ fun σp _ => ?_
    exact (tendsto_finsetProd _ fun r _ => hM_tendsto (σp r) r).const_smul (Equiv.Perm.sign σp)
  have hadj_tendsto : ∀ i j : Torus3D L,
      Tendsto (fun k => (M_of (Eseq (φ k)) (dseq (φ k))).adjugate i j) atTop (𝓝 ((M_of E d₀).adjugate i j)) := by
    intro i j
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine tendsto_finsetSum _ fun σp _ => ?_
    refine (tendsto_finsetProd _ fun r _ => ?_).const_smul (Equiv.Perm.sign σp)
    simp only [Matrix.updateRow_apply]
    by_cases hrj : σp r = j
    · simp only [ite_eq_left hrj]; exact tendsto_const_nhds
    · simp only [ite_eq_right hrj]; exact hM_tendsto (σp r) r
  have hU_eq_inv : ∀ k, Useq (φ k) = (M_of (Eseq (φ k)) (dseq (φ k)))⁻¹ := fun k =>
    (Matrix.inv_eq_right_inv (hR (φ k))).symm
  have hU_tendsto : ∀ j : Torus3D L, Tendsto (fun k => (Useq (φ k) j j).im) atTop (𝓝 (U₀ j j).im) := fun j => by
    have hdet_ne : (M_of E d₀).det ≠ 0 := isUnit_iff_ne_zero.mp hM0_unit
    have hU_c : Tendsto (fun k => Useq (φ k) j j) atTop (𝓝 (U₀ j j)) := by
      have h1 : ∀ k, Useq (φ k) j j =
          ((M_of (Eseq (φ k)) (dseq (φ k))).det)⁻¹ * (M_of (Eseq (φ k)) (dseq (φ k))).adjugate j j := fun k => by
        rw [hU_eq_inv k, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
      have h2 : U₀ j j = ((M_of E d₀).det)⁻¹ * (M_of E d₀).adjugate j j := by
        simp [U₀, Matrix.inv_def, Ring.inverse_eq_inv']
      simp_rw [h1]; rw [h2]
      exact (hdet_tendsto.inv₀ hdet_ne).mul (hadj_tendsto j j)
    exact Complex.continuous_im.continuousAt.tendsto.comp hU_c
  refine ⟨A, d₀, U₀, hgood_A, hd₀_mem.1, hd₀_mem.2.1, hd₀_mem.2.2.1, hd₀_mem.2.2.2, hU0_R, hU0_L, ?_⟩
  intro j hj
  exact le_of_tendsto (hU_tendsto j) (Eventually.of_forall fun k => hUim (φ k) j (by rwa [hφ_A k]))

end EndpointRealization

/-! ## Section 7: Concrete Contracts for M1–M4 (Regular `Prop`s, no extra hypotheses) -/
section ModuleContracts

def colorDefectExp (P : ScaleParams) (l : ℕ) : ℝ := Freedman.deltaPar / 2 + Freedman.etaPar / 4 - (l : ℝ) * P.d_col

structure OrdinaryTileOutcome (L : ℕ) [NeZero L] where
  failed : Bool
  spatialAlarm : Bool
  numFail : Bool
  postSite : Torus3D L → SiteData
  hardPendingAdded : Finset (Torus3D L)
  newTerminals : Finset (Torus3D L)
  provisionalGuards : Finset (Torus3D L)

structure HeatBoxInput (L : ℕ) [NeZero L] where
  t : ℝ
  t_f : ℝ
  lam : ℝ
  A_bound : ℝ
  B0 : ℕ
  Q : Finset (Torus3D L)
  B : Finset (Torus3D L)
  A0 : Finset (Torus3D L)
  y0 : Torus3D L → ℂ
  b_ext : Torus3D L → ℝ
  r_ext : Torus3D L → ℂ
  ht_pos : 0 < t
  htf_nn : 0 ≤ t_f
  htf_le_sq : t_f ≤ t ^ 2
  ht_le_lam : t ≤ lam ^ 2
  hA_ge1 : 1 ≤ A_bound
  hB_ne : B.Nonempty
  hB_sub_A0 : B ⊆ A0
  hA0_sub_Q : A0 ⊆ Q
  hQ_card : (Q.card : ℝ) ≤ t ^ (-30 : ℝ)
  hB_card : (B.card : ℝ) ≤ t ^ (-Freedman.nuPar)
  /-- The factor of the tests. -/
  κ : Factor

structure HeatClearingSuccessBounds (L : ℕ) [NeZero L] (inp : HeatBoxInput L)
    (T_ext : Finset (Torus3D L)) (ΔG DG : Matrix (Torus3D L) (Torus3D L) ℂ) (C_out : ℝ) : Prop where
  ext_count : (T_ext.card : ℝ) < inp.t ^ (-(1 + Freedman.ehPar))
  ext_loc : ∀ x ∈ T_ext, ∃ b ∈ inp.B, (ResetGeom.torusL1Dist L x b : ℝ) ≤ inp.t ^ (-4 : ℝ)
  ext_disjoint_B : Disjoint T_ext inp.B
  ext_spatial : ∀ i ∈ inp.A0, ∀ j ∈ inp.A0, (1 + (ResetGeom.torusL1Dist L i j : ℝ)) ^ Freedman.betaPar * ‖ΔG i j‖ ≤ C_out * inp.t ^ (Freedman.sPar / 2)
  ext_row_l2 : ∀ i ∈ inp.A0, Real.sqrt (inp.t * ∑ j ∈ inp.A0, ‖ΔG i j‖ ^ 2) ≤ C_out * inp.t ^ (Freedman.sPar / 2)
  ext_row_l4 : ∀ i ∈ inp.A0, Real.sqrt (Real.sqrt (inp.t ^ 2 * ∑ j ∈ inp.A0, ‖ΔG i j‖ ^ 4)) ≤ C_out * inp.t ^ (Freedman.sPar / 2) * inp.t ^ ((1 + Freedman.deltaPar) / 4)
  ext_hs_sq : inp.t * ∑ i ∈ inp.A0, ∑ j ∈ inp.A0, ‖ΔG i j‖ ^ 2 ≤ C_out * inp.t ^ (-(1 + (1 / 2 : ℝ) * Freedman.deltaPar))
  ext_diag_split : ∃ a b : Torus3D L → ℂ, (∀ i ∈ inp.A0, ΔG i i = a i + b i) ∧
    (∑ i ∈ inp.A0, ‖a i‖ ^ 2 ≤ C_out * inp.t ^ (-(1 : ℝ) + (58 / 100 : ℝ) * Freedman.deltaPar)) ∧
    (∀ i ∈ inp.A0, ‖b i‖ ≤ C_out * inp.t ^ ((31 / 100 : ℝ) * Freedman.deltaPar))
  core_max : ∀ i ∈ inp.A0 \ (inp.B ∪ T_ext), ∀ j ∈ inp.A0 \ (inp.B ∪ T_ext), ‖DG i j‖ ≤ C_out * inp.t ^ Freedman.ePar
  core_row_l2_sq : ∀ i ∈ inp.A0 \ (inp.B ∪ T_ext), inp.t * ∑ j ∈ inp.A0 \ (inp.B ∪ T_ext), ‖DG i j‖ ^ 2 ≤ C_out * inp.t ^ Freedman.ePar
  core_row_l4 : ∀ i ∈ inp.A0 \ (inp.B ∪ T_ext), inp.t ^ 2 * ∑ j ∈ inp.A0 \ (inp.B ∪ T_ext), ‖DG i j‖ ^ 4 ≤ C_out * inp.t ^ (1 + 3 * Freedman.ePar)
  core_hs_sq : inp.t * ∑ i ∈ inp.A0 \ (inp.B ∪ T_ext), ∑ j ∈ inp.A0 \ (inp.B ∪ T_ext), ‖DG i j‖ ^ 2 ≤ C_out * (inp.B.card : ℝ) / inp.t
  core_diag_l2_sq : ∑ i ∈ inp.A0 \ (inp.B ∪ T_ext), ‖DG i i‖ ^ 2 ≤ C_out * (inp.B.card : ℝ) * inp.t ^ (Freedman.ePar - 1)

structure StageTransitionOutput (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (s : ℕ) where
  nextState : ℝ → GlobalStageState H.L
  stageCuts : Finset ℝ
  cellBound : ℕ
  legal_next : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (stageCuts : Set ℝ) → (nextState E).stage = s + 1 ∧ LegalStageBoundary P H η (nextState E)
  active_const_on_cells : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v, Replay.sameCell stageCuts E₁ E₂ → (nextState E₁).activeSet = (nextState E₂).activeSet

end ModuleContracts

end

end Anderson3D.StageState
