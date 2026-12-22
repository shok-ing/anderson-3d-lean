import Anderson3D.AugRunKclose

/-!
# The norm of the kernel of squares along the finished run

* `kernel_step`: `‖K_{n+1}‖ ≤ θ ‖K_n‖ + C x_n` through sweep, first reset, commit and second reset, `x_n = clock n ^ rateExp`.
* `FinKer N k`: `‖K_n‖ ≤ N (1 - 1/(N+1))^n` for the records of the run. `N` comes before the disorder, the volume, the
  length of the run, the sample and the energy.
* **`exists_finKer`**: `FinKer N k` for all large `N`, for all constants `k` with the given `q`, `Cin` and small horizons.
-/

namespace Anderson3D.AugSweep

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.GapALegalForm
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}
  {z : Hz k} {T : StoredData z.I}

/-- At a legal state the kernel has norm at most `1`. -/
lemma legal_kernel_one {η : Torus3D z.H.L → Bool} {N : GlobalStageState z.H.L} (h : LegalStageBoundary z.P z.H η N) :
    Traces.OpNormLe N.activeK 1 := by
  have hA : ∀ i ∈ N.activeSet, 0 < ‖N.siteA i‖ := fun i hi => z.P.hcA_pos.trans_le (h.A_bounds i hi).1
  exact activeK_norm_le_one (by have := z.H.hL_ge8; omega) N h.inv_left (h.t_eq ▸ (z.H.clock_pos _).le)
    (fun i hi => norm_pos_iff.1 (hA i hi)) h.exact_reset
    fun i hi => div_pos (z.P.hcr_pos.trans_le (h.r_bounds i hi).1) (hA i hi)

set_option maxRecDepth 4000 in
lemma exec_t {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type} {D : ExecDataM P H X V}
    {ω : FullOmega H.L H.m X V} {s : Fin H.m} {st : ℝ → GlobalStageState H.L} {E : ℝ} :
    (execSweepStateM D ω s st E).t = H.clock (s.val + 1) := rfl

/-- `‖K‖` through one stage. -/
theorem StageView.kernel_step {C : ℝ} (hR : NormRow z T C) (hC : 0 ≤ C) {ω : z.Om} {n : ℕ} {hn : n + 1 ≤ z.H.m}
    {st : ℝ → GlobalStageState z.H.L} {cuts : Finset ℝ} {E : ℝ} {N : GlobalStageState z.H.L}
    (V : StageView z T ω n hn st cuts E N)
    (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T)
    (hE : E ∈ Ioo z.P.u z.P.v) {r : ℝ} (hr1 : r ≤ 1) (hr : Traces.OpNormLe (st E).activeK r) :
    Traces.OpNormLe N.activeK (sweepTheta z.P.w z.P.ρ_shift * r + (C + kerCK k) * errClk z n) := by
  have q1 := hR ω ⟨n, hn⟩ st cuts V.buf E hE V.off r hr1 hr
  obtain ⟨g1, g2, g3⟩ := V.close_all L h1 h2 h3 h4 hE
  have q0 := exec_t (D := Ex3 z T) (ω := ω) (s := ⟨n, hn⟩) (st := st) (E := E)
  have q0' : (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).t = z.H.clock (n + 1) := by with_reducible exact q0
  have q2 := by with_reducible exact kernel_close_num z n V.legal g1 q0' g2 g3 q1
  refine Traces.opNormLe_mono q2 ?_
  have e1 : GapAJoin.formClk (z.H.clock n) ≤ errClk z n := by
    unfold GapAJoin.formClk errClk
    exact Real.rpow_le_rpow_of_exponent_ge (z.H.clock_pos n) (z.H.clock_le_one n)
      (by unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num)
  have e2 := mul_le_mul_of_nonneg_left e1 hC
  change _ + C * GapAJoin.formClk (z.H.clock n) + _ ≤ _
  linarith

/-- The factor of one step. -/
def kerTheta (k : Consts3 ha hab hb) : ℝ := sweepTheta (refP k).w (refP k).ρ_shift

/-- The rate of the kernel. -/
def kerRate (k : Consts3 ha hab hb) : ℝ := (1 + max (kerTheta k) (k.q ^ rateExp)) / 2

lemma kerRate_facts (k : Consts3 ha hab hb) : 0 < kerRate k ∧ kerRate k < 1 ∧ 0 < kerTheta k ∧ kerTheta k < kerRate k ∧
    k.q ^ rateExp ≤ kerRate k := by
  have hw2 : (refP k).w ≤ 1 / 2 := by linarith [(refP k).hw_lt_quarter]
  have h1 : kerTheta k < 1 := sweepTheta_lt (refP k).hw_pos hw2 (refP k).hρ_lt1
  have h2 : 0 < kerTheta k := sweepTheta_pos (refP k).hw_pos hw2 (refP k).hρ_lt1
  have h3 : k.q ^ rateExp < 1 := Real.rpow_lt_one (by linarith [k.hq_lo]) k.hq_lt1
    (by unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num)
  have h4 : max (kerTheta k) (k.q ^ rateExp) < 1 := max_lt h1 h3
  have h5 := le_max_left (kerTheta k) (k.q ^ rateExp)
  have h6 := le_max_right (kerTheta k) (k.q ^ rateExp)
  unfold kerRate
  exact ⟨by linarith, by linarith, h2, by linarith, by linarith⟩

lemma errClk_le_pow (z : Hz k) (n : ℕ) : errClk z n ≤ kerRate k ^ n := by
  have hq0 : 0 < k.q := by linarith [k.hq_lo]
  have h1 : z.H.clock n ≤ k.q ^ n := by
    rw [clock_eq]
    exact mul_le_of_le_one_right (pow_nonneg hq0.le n) (z.H.clock_le_one 0)
  have h2 : 0 ≤ rateExp := by unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num
  calc errClk z n ≤ (k.q ^ n) ^ rateExp := Real.rpow_le_rpow (z.H.clock_pos n).le h1 h2
    _ = (k.q ^ rateExp) ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, mul_comm, Real.rpow_mul hq0.le, Real.rpow_natCast]
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hq0.le _) (kerRate_facts k).2.2.2.2 n

/-- The constant of the recursion. -/
def kerB (C : ℝ) (k : Consts3 ha hab hb) : ℝ := max 1 ((C + kerCK k) / (kerRate k - kerTheta k))

/-- **The kernel along the run**, from `NormRow`. -/
theorem run_kernel {C : ℝ} (hR : NormRow z T C) (hC : 0 ≤ C) (L : LocalRow z T) (h1 : SoundRow z T)
    (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T) (h5 : SecondNearRow z T)
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v) :
    ∀ (n : ℕ) (hn : n ≤ z.H.m), E ∉ ((run3 L h1 h2 h3 h4 h5 G ω n hn).cuts : Set ℝ) →
      Traces.OpNormLe ((run3 L h1 h2 h3 h4 h5 G ω n hn).state E).activeK (min 1 (kerB C k * kerRate k ^ n)) := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := kerRate_facts k
  have hB : 1 ≤ kerB C k := le_max_left _ _
  have hB2 : C + kerCK k ≤ kerB C k * (kerRate k - kerTheta k) :=
    (div_le_iff₀ (sub_pos.2 r4)).1 (le_max_right _ _)
  intro n
  induction n with
  | zero =>
    intro hn hc
    have hleg := ((run3 L h1 h2 h3 h4 h5 G ω 0 hn).legal E hE hc).2
    refine Traces.opNormLe_mono (legal_kernel_one hleg) (le_min le_rfl ?_)
    rw [pow_zero, mul_one]; exact hB
  | succ n ih =>
    intro hn hc
    have hc' : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).cuts : Set ℝ) := fun h =>
      hc (run_cuts_step L h1 h2 h3 h4 h5 G ω n hn h)
    have q0 := ih (Nat.le_of_succ_le hn) hc'
    have V := run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc
    have q1 := V.kernel_step hR hC L h1 h2 h3 h4 hE (min_le_left _ _) q0
    refine ⟨le_min zero_le_one (by positivity), fun v => ?_⟩
    have q2 := (legal_kernel_one V.legal).2 v
    have q3 := q1.2 v
    have hv := Traces.vecNorm_nonneg v
    have e1 : sweepTheta z.P.w z.P.ρ_shift = kerTheta k := rfl
    have e2 := mul_le_mul_of_nonneg_left (min_le_right 1 (kerB C k * kerRate k ^ n)) r3.le
    have e3 := mul_le_mul_of_nonneg_left (errClk_le_pow z n) (add_nonneg hC (kerCK_nn k))
    have e4 := mul_le_mul_of_nonneg_right hB2 (pow_nonneg r1.le n)
    have e5 : kerTheta k * min 1 (kerB C k * kerRate k ^ n) + (C + kerCK k) * errClk z n ≤
        kerB C k * kerRate k ^ (n + 1) := by
      rw [pow_succ]
      calc _ ≤ kerTheta k * (kerB C k * kerRate k ^ n) + kerB C k * (kerRate k - kerTheta k) * kerRate k ^ n :=
            add_le_add e2 (e3.trans e4)
        _ = _ := by ring
    rw [e1] at q3
    have q4 := q3.trans (mul_le_mul_of_nonneg_right e5 hv)
    rcases le_total 1 (kerB C k * kerRate k ^ (n + 1)) with h | h
    · rw [min_eq_left h]; exact q2
    · rw [min_eq_right h]; exact q4

/-- `C ϑ^n ≤ N (1 - 1/(N+1))^n` for large `N`. -/
lemma rate_le {C ϑ : ℝ} (h0 : 0 < ϑ) (h1 : ϑ < 1) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ n : ℕ,
    C * ϑ ^ n ≤ N * (1 - 1 / ((N : ℝ) + 1)) ^ n := by
  obtain ⟨N₀, hN⟩ := exists_nat_ge (max C (1 - ϑ)⁻¹)
  refine ⟨N₀, fun N hNN n => ?_⟩
  have h2 : (N₀ : ℝ) ≤ N := by exact_mod_cast hNN
  have h3 : (1 - ϑ)⁻¹ ≤ (N : ℝ) + 1 := by linarith [(le_max_right C (1 - ϑ)⁻¹).trans hN]
  have h4 : 1 / ((N : ℝ) + 1) ≤ 1 - ϑ := by
    rw [one_div]; exact inv_le_of_inv_le₀ (by linarith) h3
  exact mul_le_mul (((le_max_left _ _).trans hN).trans h2) (pow_le_pow_left₀ h0.le (by linarith) n)
    (pow_nonneg h0.le n) (Nat.cast_nonneg N)

/-- **Smallness of the kernel of squares along the finished run**, with one number `N` for all
horizons, samples, stages and energies: the norm is at most `N (1 - 1/(N+1))^n` at stage `n`. -/
def FinKer (N : ℕ) (k : Consts3 ha hab hb) : Prop :=
  ∀ (z : Hz k) (T : StoredData z.I) (L : LocalRow z T) (h1 : SoundRow z T)
    (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T) (h5 : SecondNearRow z T)
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m),
    ∀ E ∈ Ioo z.P.u z.P.v, E ∉ ((run3 L h1 h2 h3 h4 h5 G ω n hn).cuts : Set ℝ) →
      Traces.OpNormLe ((recOf ((run3 L h1 h2 h3 h4 h5 G ω n hn).state E)).K (z.H.clock n))
        (N * (1 - 1 / ((N : ℝ) + 1)) ^ n)

lemma kerNum_mono {N N' : ℕ} (h : N ≤ N') (n : ℕ) :
    (N : ℝ) * (1 - 1 / ((N : ℝ) + 1)) ^ n ≤ N' * (1 - 1 / ((N' : ℝ) + 1)) ^ n := by
  have h1 : (N : ℝ) ≤ N' := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h2 : 1 / ((N' : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have h3 : 1 / ((N : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  exact mul_le_mul h1 (pow_le_pow_left₀ (by linarith) (by linarith) n) (pow_nonneg (by linarith) n) (h0.trans h1)

lemma FinKer.mono {N N' : ℕ} (hN : FinKer N k) (h : N ≤ N') : FinKer N' k :=
  fun z T L h1 h2 h3 h4 h5 G ω n hn E hE hc =>
    Traces.opNormLe_mono (hN z T L h1 h2 h3 h4 h5 G ω n hn E hE hc) (kerNum_mono h n)

/-- **`FinKer` in full.** `ℓ₀` and `Ex₀` depend on the band, `q` and `Cin` only; `N₀` depends on `k`. -/
theorem exists_finKer (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1)
    {Cin : ℝ} (hCin : 0 ≤ Cin) (hsp : 2 * stage0Csp ≤ Cin) :
    ∃ (ℓ₀ : ℝ) (Ex₀ : ℝ → Prop), 0 < ℓ₀ ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), Ex₀ t) ∧
      ∀ k : Consts3 ha hab hb, k.q = q → k.Cin = Cin →
        (∀ z : Hz k, z.H.lam ≤ ℓ₀ ∧ ∀ s, Ex₀ (z.H.clock s)) → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → FinKer N k := by
  obtain ⟨C, ℓ₀, Ex₀, p0, p1, p2, h⟩ := exists_normRow ha hab hb q hq_lo hq_lt1 hCin hsp
  refine ⟨ℓ₀, Ex₀, p1, p2, fun k eq ei hz => ?_⟩
  obtain ⟨r1, r2, -⟩ := kerRate_facts k
  obtain ⟨N₀, hN₀⟩ := rate_le (C := kerB C k + 2 * wdK k ^ 2) r1 r2
  refine ⟨N₀, fun N hN => ?_⟩
  intro z T L h1 h2 h3 h4 h5 G ω n hn E hE hc
  have q1 := run_kernel (h k eq ei z T (hz z).1 (hz z).2 h1 h2) p0.le L h1 h2 h3 h4 h5 G ω hE n hn hc
  have hb := (run3 L h1 h2 h3 h4 h5 G ω n hn).buf.1.1 E hE hc
  have hleg := hb.1.buf.legal
  have ht : ((run3 L h1 h2 h3 h4 h5 G ω n hn).state E).t = z.H.clock n := by
    rw [hleg.t_eq, hb.1.buf.stage_eq]
  have q2 := recK_legal z n hleg ht q1
  rw [ht] at q2
  refine Traces.opNormLe_mono q2 (le_trans ?_ (hN₀ N hN n))
  have e1 := mul_le_mul_of_nonneg_left (errClk_le_pow z n) (show 0 ≤ 2 * wdK k ^ 2 by positivity)
  have e2 := min_le_right 1 (kerB C k * kerRate k ^ n)
  linarith

end

end Anderson3D.AugSweep
