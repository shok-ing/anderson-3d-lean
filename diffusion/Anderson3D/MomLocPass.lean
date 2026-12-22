import Anderson3D.MomLocEnds
import Anderson3D.MsdPass

/-!
# The passage between two sweeps along the run

Moment proof, steps 13 and 14.

* `ok_mono`, `cuts_mono`: the constant of a family of cuts may be enlarged.
* `con_one`: the contraction is trivial when the diagonal vanishes.
* `BK`: a constant above the bounds of the vectors of the contractions.
* **`RunIn.pass`**: the hypothesis of `stage_step`, from `pass_step`.
-/

namespace Anderson3D.MomRun

open scoped BigOperators Topology
open Finset Filter
open Anderson3D Anderson3D.StageState Anderson3D.GapC Anderson3D.Msd
open AndersonTools
open Anderson3D.Operator Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapAL Anderson3D.GapAUniform
open Anderson3D.Multiscale Anderson3D.SweepReset Anderson3D.Stage0Discharge
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep Anderson3D.Buf0
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.GapALegal

noncomputable section

set_option linter.unusedSectionVars false

section Mono

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {Q : CutSys V E} {ρ : V → V → ℝ} {C C' : ℝ}

lemma ok_mono (h : Q.Ok ρ C) (hC : C ≤ C') (hρ : ∀ i j, 0 ≤ ρ i j) : Q.Ok ρ C' where
  w0 := h.w0
  φ0 := h.φ0
  ψ0 := h.ψ0
  φC e a := (h.φC e a).trans hC
  ψC e a := (h.ψC e a).trans hC
  up a b := (h.up a b).trans (mul_le_mul_of_nonneg_right hC (hρ a b))
  decl a x := (h.decl a x).trans (mul_le_mul_of_nonneg_right hC (hρ a x))
  decr x b := (h.decr x b).trans (mul_le_mul_of_nonneg_right hC (hρ x b))

lemma tot_nn (h : Q.Ok ρ C) (i j : V) : 0 ≤ Q.tot i j :=
  sum_nonneg fun e _ => mul_nonneg (h.w0 e) (mul_nonneg (h.φ0 e i) (h.ψ0 e j))

lemma cuts_mono (h : Cuts ρ C) (hC : C ≤ C') (hρ : ∀ i j, 0 ≤ ρ i j) : Cuts ρ C' := by
  obtain ⟨n, Q, h1, h2⟩ := h
  exact ⟨n, Q, ok_mono h1 hC hρ, fun a b => (h2 a b).trans (mul_le_mul_of_nonneg_right hC (tot_nn h1 a b))⟩

end Mono

lemma endB_one {L : ℕ} [NeZero L] (st : GlobalStageState L) (av : Torus3D L → ℝ) : endB st av 1 = fun _ => 0 := by
  funext i; unfold endB; simp

lemma con_one {L : ℕ} [NeZero L] (st : GlobalStageState L) (av : Torus3D L → ℝ) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) :
    Con (kerSt st * Matrix.diagonal (endB st av 1)) (fun _ => 1) η := by
  rw [endB_one]
  refine ⟨fun i j => ?_, fun _ => one_pos, h0, fun i => ?_⟩
  · rw [Matrix.mul_diagonal, mul_zero]
  · simp only [Matrix.mul_diagonal, mul_zero, sum_const_zero, mul_one]
    linarith

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {c : Consts4 ha hab hb}

/-- `pass_step` for the accumulator given by an equation. -/
theorem pass_acc (k : Consts3 ha hab hb) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (z : Hz k) (T : StoredData z.I) (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
      (h4 : JoinRow z T) (h5 : SecondNearRow z T) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) (n : ℕ)
      (hn : n + 1 ≤ z.H.m), Late z n → ∀ (E : ℝ), E ∈ Set.Ioo z.P.u z.P.v →
      E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ) →
      ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).pendingSet = ∅ →
      (∀ j (hj : j < (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order.length),
        ω ∉ badAt (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩ j hj (runAcc3 L h1 h2 h3 h4 h5 G n hn E j)) →
      ∀ (N : GlobalStageState z.H.L), N = (run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E →
      ∀ (av : Torus3D z.H.L → ℝ), (av = fun i => ‖((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).siteA i‖ +
        sitC (refP k) * Real.sqrt (z.H.clock n)) →
      ∀ (M : Matrix (Torus3D z.H.L) (Torus3D z.H.L) ℝ) (B : ℝ → Torus3D z.H.L → ℝ)
        (_ : M = accK (z.H.clock n) (prefixAccM ((Ex3 z T).sched ⟨n, hn⟩) ω
          ((Ex3 z T).dec ω ⟨n, hn⟩ (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E)
          ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E) ((Ex3 z T).sched ⟨n, hn⟩).order.length).st
          (prefixAccM ((Ex3 z T).sched ⟨n, hn⟩) ω
          ((Ex3 z T).dec ω ⟨n, hn⟩ (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E)
          ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E) ((Ex3 z T).sched ⟨n, hn⟩).order.length).mass)
        (_ : ∀ β, B β = accB av β (prefixAccM ((Ex3 z T).sched ⟨n, hn⟩) ω
          ((Ex3 z T).dec ω ⟨n, hn⟩ (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E)
          ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E) ((Ex3 z T).sched ⟨n, hn⟩).order.length).st
          (prefixAccM ((Ex3 z T).sched ⟨n, hn⟩) ω
          ((Ex3 z T).dec ω ⟨n, hn⟩ (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E)
          ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E) ((Ex3 z T).sched ⟨n, hn⟩).order.length).mass)
        {ι : Type} [Fintype ι] {Q : CutSys (Torus3D z.H.L) ι} {ρ : Torus3D z.H.L → Torus3D z.H.L → ℝ} {C₁ β η : ℝ}
        {v v' : Torus3D z.H.L → ℝ} (b9 : Torus3D z.H.L → ℝ), (b9 = fun i => if i ∈ N.activeSet then
          (‖N.siteA i‖ + sitC (refP k) * Real.sqrt (z.H.clock (n + 1))) ^ 2 * (1 - β / z.P.q) else 0) → Q.Ok ρ C₁ → Cuts ρ C₁ → (∀ i j, ρ i j ≤ C₁ * Q.tot i j) →
        WOk ρ (Fintype.card (Torus3D z.H.L)) C₁ → 0 < β → β ≤ z.P.q → η ≤ 1 →
        Con (M * Matrix.diagonal (B β)) v η →
        Con (kerSt N * Matrix.diagonal b9) v' η →
        (∀ i, C₁⁻¹ ≤ v i ∧ v i ≤ C₁) → (∀ i, C₁⁻¹ ≤ v' i ∧ v' i ≤ C₁) →
        K * C₁ ^ 14 * (η⁻¹) ^ 2 * z.H.clock n ^ rateExp ≤ 1 →
        wsum Q.tot (pot (kerSt N) b9) ≤
          z.P.q * (wsum Q.tot (pot M (B β)) +
            K * C₁ ^ 14 * (η⁻¹) ^ 2 * z.H.clock n ^ rateExp *
              (wsum Q.tot (pot M (B β)) +
                Fintype.card (Torus3D z.H.L))) := by
  obtain ⟨K, hK, H⟩ := pass_step k
  refine ⟨K, hK, ?_⟩
  intro z T L h1 h2 h3 h4 h5 G ω n hn hl E hE hc hp hbad N hN av hav M B hM hB ι _ Q ρ C₁ β η v v' b9 hb9 a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3
  have hB' := hB β
  generalize B β = B' at hB' a8 ⊢
  subst hN
  subst hav
  subst hM
  subst hB'
  subst hb9
  have k0 := @H z T L h1 h2 h3 h4 h5 G ω n hn hl E hE hc hp hbad
  dsimp only at k0
  have k1 := @k0 ι _ Q ρ C₁ β η v v' a1 a2 a3 a4 a5 a6 a7
  have k3 := k1 (by with_reducible exact a8)
  have k4 := k3 (by with_reducible exact a9)
  have k5 := k4 b1 b2 b3
  with_reducible exact k5

/-- `pass_acc` with the accumulator of the first trials. -/
theorem pass_run (k : Consts3 ha hab hb) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (z : Hz k) (T : StoredData z.I) (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
      (h4 : JoinRow z T) (h5 : SecondNearRow z T) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) (n : ℕ)
      (hn : n + 1 ≤ z.H.m), Late z n → ∀ (E : ℝ), E ∈ Set.Ioo z.P.u z.P.v →
      E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ) →
      ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).pendingSet = ∅ →
      (∀ j (hj : j < (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order.length),
        ω ∉ badAt (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩ j hj (runAcc3 L h1 h2 h3 h4 h5 G n hn E j)) →
      ∀ (st N : GlobalStageState z.H.L), st = (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E →
      N = (run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E →
      ∀ (ℓ : ℕ), ℓ = (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order.length →
      ∀ (S : GlobalStageState z.H.L) (Ma : Torus3D z.H.L → ℝ), S = (runAcc3 L h1 h2 h3 h4 h5 G n hn E ℓ ω).st →
        Ma = (runAcc3 L h1 h2 h3 h4 h5 G n hn E ℓ ω).mass →
      ∀ {ι : Type} [Fintype ι] {Q : CutSys (Torus3D z.H.L) ι} {ρ : Torus3D z.H.L → Torus3D z.H.L → ℝ} {C₁ β η : ℝ}
        {v v' : Torus3D z.H.L → ℝ}, Q.Ok ρ C₁ → Cuts ρ C₁ → (∀ i j, ρ i j ≤ C₁ * Q.tot i j) →
        WOk ρ (Fintype.card (Torus3D z.H.L)) C₁ → 0 < β → β ≤ z.P.q → η ≤ 1 →
        Con (accK (z.H.clock n) S Ma * Matrix.diagonal (accB (avS k (z.H.clock n) st) β S Ma)) v η →
        Con (kerSt N * Matrix.diagonal (endB N (avS k (z.H.clock (n + 1)) N) (β / z.P.q))) v' η →
        (∀ i, C₁⁻¹ ≤ v i ∧ v i ≤ C₁) → (∀ i, C₁⁻¹ ≤ v' i ∧ v' i ≤ C₁) →
        K * C₁ ^ 14 * (η⁻¹) ^ 2 * z.H.clock n ^ rateExp ≤ 1 →
        wsum Q.tot (pot (kerSt N) (endB N (avS k (z.H.clock (n + 1)) N) (β / z.P.q))) ≤
          z.P.q * (wsum Q.tot (pot (accK (z.H.clock n) S Ma) (accB (avS k (z.H.clock n) st) β S Ma)) +
            K * C₁ ^ 14 * (η⁻¹) ^ 2 * z.H.clock n ^ rateExp *
              (wsum Q.tot (pot (accK (z.H.clock n) S Ma) (accB (avS k (z.H.clock n) st) β S Ma)) +
                Fintype.card (Torus3D z.H.L))) := by
  obtain ⟨K, hK, H⟩ := pass_acc k
  refine ⟨K, hK, ?_⟩
  intro z T L h1 h2 h3 h4 h5 G ω n hn hl E hE hc hp hbad st N hst hN ℓ hℓ S Ma hS hMa ι _ Q ρ C₁ β η v v' a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3
  have hℓ' : ℓ = ((Ex3 z T).sched ⟨n, hn⟩).order.length := hℓ
  rw [runAcc3_def] at hS hMa
  rw [hℓ'] at hS hMa
  refine H z T L h1 h2 h3 h4 h5 G ω n hn hl E hE hc hp hbad N hN (avS k (z.H.clock n) st) (by rw [hst]; rfl)
    (accK (z.H.clock n) S Ma) (fun β => accB (avS k (z.H.clock n) st) β S Ma) (by rw [hS, hMa]) (fun β => by rw [hS, hMa])
    (endB N (avS k (z.H.clock (n + 1)) N) (β / z.P.q)) rfl a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3

/-- A bound of the vectors of the contractions. -/
def BK (c : Consts4 ha hab hb) (C : ℝ) : ℝ := max (C ^ 3) (max (upP (refP c.k)) (loP (refP c.k))⁻¹)

lemma BK_one {C : ℝ} (hC : 1 ≤ C) : 1 ≤ BK c C := (one_le_pow₀ hC).trans (le_max_left _ _)

lemma bd_end {C C₁ v : ℝ} (hC : 1 ≤ C) (hC₁ : 1 ≤ C₁) (h : (C ^ 3)⁻¹ ≤ v ∧ v ≤ C ^ 3) : (BK c C * C₁)⁻¹ ≤ v ∧ v ≤ BK c C * C₁ := by
  have h1 : C ^ 3 ≤ BK c C * C₁ := (le_max_left _ _).trans (le_mul_of_one_le_right (zero_le_one.trans (BK_one hC)) hC₁)
  have h0 : 0 < C ^ 3 := by positivity
  exact ⟨(inv_anti₀ h0 h1).trans h.1, h.2.trans h1⟩

lemma bd_start {C C₁ v : ℝ} (hC : 1 ≤ C) (hC₁ : 1 ≤ C₁) (h : loP (refP c.k) ≤ v ∧ v ≤ upP (refP c.k)) :
    (BK c C * C₁)⁻¹ ≤ v ∧ v ≤ BK c C * C₁ := by
  have h0 : BK c C ≤ BK c C * C₁ := le_mul_of_one_le_right (zero_le_one.trans (BK_one hC)) hC₁
  have h1 : upP (refP c.k) ≤ BK c C * C₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans h0
  have h2 : (loP (refP c.k))⁻¹ ≤ BK c C * C₁ := ((le_max_right _ _).trans (le_max_right _ _)).trans h0
  exact ⟨(inv_le_of_inv_le₀ (loP_pos _) h2).trans h.1, h.2.trans h1⟩

lemma rho_nn {L : ℕ} [NeZero L] {R : ℝ} (hR : 0 < R) (p : ℕ) (i j : Torus3D L) : 0 ≤ rhoW (dT L) R p i j :=
  add_nonneg zero_le_one (pow_nonneg (div_nonneg (dT_met.nn i j) hR.le) _)

/-- **The passage between two sweeps along the run.** -/
theorem exists_pass (c : Consts4 ha hab hb) {C : ℝ} (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ {V : ViolRows c} {R : Rows c.k} {z : Hz c.k} {E : ℝ},
    RunIn V R z C E → ∀ {j₀ n n' : ℕ}, j₀ ≤ n → ∀ (hn : n + 1 ≤ z.H.m), n < n' → n' ≤ z.H.m → Late z n →
    ∀ {EQ : Type} [Fintype EQ] {Q : CutSys (Torus3D z.H.L) EQ} {S W C₁ K₂ κ : ℝ} {p : ℕ},
    (∀ (s : ℕ) (hs : s + 1 ≤ z.H.m), n ≤ s → s < n' → StageK c z ⟨s, hs⟩ C (z.H.clock n' / z.H.clock s) κ p Q C₁ K₂ S W) →
    K * (BK c C * C₁) ^ 14 * ((z.H.clock n' / z.H.clock n / 4)⁻¹) ^ 2 * z.H.clock n ^ rateExp ≤ 1 →
    ∀ ω ∈ Al R z E j₀ (n + 1), obsR R z Q E (z.H.clock n' / z.H.clock (n + 1)) (n + 1) ω ≤
      z.P.q * (endX V R z Q E (z.H.clock n' / z.H.clock n) n hn
          (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length ω +
        K * (BK c C * C₁) ^ 14 * ((z.H.clock n' / z.H.clock n / 4)⁻¹) ^ 2 * z.H.clock n ^ rateExp *
          (endX V R z Q E (z.H.clock n' / z.H.clock n) n hn
            (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length ω + (z.H.L : ℝ) ^ 3)) := by
  obtain ⟨K, hK, H⟩ := pass_run c.k
  refine ⟨K, hK, ?_⟩
  intro V R z E hR j₀ n n' hj₀ hn hnn hn'm hl EQ _ Q S W C₁ K₂ κ p SC herr ω hω
  have S0 := SC n hn le_rfl hnn
  have hq0 := z.P.hq0
  have hclk : z.H.clock n' / z.H.clock (n + 1) = z.H.clock n' / z.H.clock n / z.P.q := by
    rw [div_div]
    congr 1
    rw [z.H.clock_succ]; exact mul_comm _ _
  have hC₁ : 1 ≤ C₁ := le_trans (one_le_pow₀ (by norm_num)) S0.wt.pC
  have hB1 : C₁ ≤ BK c C * C₁ := le_mul_of_one_le_left (by linarith) (BK_one hC)
  have hR0 := S0.wt.R0
  have hρ := rho_nn (L := z.H.L) hR0 (p + 1)
  have hη : 0 < z.H.clock n' / z.H.clock n / 4 := by have := S0.β0; linarith
  have hη1 : z.H.clock n' / z.H.clock n / 4 ≤ 1 := by have := S0.βq; have := z.P.hq_lt1; linarith
  have hD : (Fintype.card (Torus3D z.H.L) : ℝ) = (z.H.L : ℝ) ^ 3 := by simp [Torus3D, ZMod.card]
  have hstn := stR_eq V R z hR.hT E (Nat.le_of_succ_le hn) ω
  have hstn1 := stR_eq V R z hR.hT E hn ω
  -- the contraction at the next boundary
  obtain ⟨v', hv', hb'⟩ : ∃ v', Con (kerSt (stR R z E (n + 1) ω) * Matrix.diagonal (endB (stR R z E (n + 1) ω)
      (avS c.k (z.H.clock (n + 1)) (stR R z E (n + 1) ω)) (z.H.clock n' / z.H.clock (n + 1)))) v' (z.H.clock n' / z.H.clock n / 4) ∧
      ∀ i, (BK c C * C₁)⁻¹ ≤ v' i ∧ v' i ≤ BK c C * C₁ := by
    rcases Nat.lt_or_ge (n + 1) n' with h | h
    · have hn2 : n + 1 + 1 ≤ z.H.m := (Nat.succ_le_of_lt h).trans hn'm
      obtain ⟨⟨v, h1, h2⟩, -⟩ := hR.start_data (hj₀.trans (Nat.le_succ n)) hn2 (hl.mono (Nat.le_succ n)) (SC (n + 1) hn2 (Nat.le_succ n) h) hω
      refine ⟨v, h1.anti hη ?_, fun i => bd_start hC hC₁ (h2 i)⟩
      rw [hclk]
      have : z.H.clock n' / z.H.clock n ≤ z.H.clock n' / z.H.clock n / z.P.q := by
        rw [le_div_iff₀ hq0]; exact mul_le_of_le_one_right S0.β0.le z.P.hq_lt1.le
      linarith
    · have e : n' = n + 1 := le_antisymm h hnn
      have e1 : z.H.clock n' / z.H.clock (n + 1) = 1 := by rw [e]; exact div_self (z.H.clock_pos _).ne'
      rw [e1]
      have h2 : 1 ≤ BK c C * C₁ := hC₁.trans hB1
      exact ⟨_, con_one _ _ hη hη1, fun _ => ⟨inv_le_one_of_one_le₀ h2, h2⟩⟩
  -- the contraction after the last tile
  have hω1 := Al_end V R z hR.hT hj₀ hn (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length hω
  obtain ⟨v, hv, hb⟩ := (hR.sweep hj₀ hn hl S0).con_end hC hη (sched_pos z n hn) hω1
  have hm := (mem_AlT V z (R.dag z)).1 hω1
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length := ⟨_, rfl⟩
  rw [← hℓ] at hv ⊢
  have k2 := H z (stdT c.k c.D z) (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join (c.second z) (R.dag z) ω n hn
    hl E hR.hE (excE_cuts V z (std_run V R hR.hT z).1 (R.dag z) (hR.hoff _) ω (n + 1) hn) (hm.1 n le_rfl hj₀) (fun j hj => hm.2.2 j hj hj)
    (stR R z E n ω) (stR R z E (n + 1) ω) hstn hstn1 ℓ hℓ _ _ rfl rfl (β := z.H.clock n' / z.H.clock n)
    (η := z.H.clock n' / z.H.clock n / 4) (v := v) (v' := v')
    (ok_mono S0.wt.Qok hB1 hρ) (cuts_mono S0.wt.cuts hB1 hρ)
    (fun i j => (S0.wt.low i j).trans (mul_le_mul_of_nonneg_right hB1 (tot_nn S0.wt.Qok i j)))
    (rhoW_ok dT_met hR0 (Nat.succ_pos p) (S0.wt.pC.trans hB1) (Nat.cast_nonneg _)) S0.β0 S0.βq hη1 (by rw [hstn]; exact hv)
    (by rw [← hclk]; exact hv') (fun i => bd_end hC hC₁ (hb i)) hb' herr
  unfold obsR endX
  rw [hclk, ← hD]
  exact k2

end

end Anderson3D.MomRun
