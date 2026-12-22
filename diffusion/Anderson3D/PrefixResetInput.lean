import Anderson3D.PrefixResetRoot
import Anderson3D.PrefixResetRun
import Anderson3D.PrefixStageForms

/-!
# The two stored resets of a stage keep the form of the state

* `start_le` : the stored values are within `κ / log (2/t)` of the root, below a clock which depends on `κ` and a bound of `Cθ` only;
* `exists_good` : `ResetGood` at every stage and every energy, for every member whose first clock is below a threshold `τ N`;
* `exists_keeps` : a stored reset of the run keeps `St`, with a loss of positions which depends on the stage only;
* `resetInput₁`, `resetInput₂` : **the statements `ResetInput₁`, `ResetInput₂` of `PrefixStageForms`**, without a hypothesis.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixReset

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.GapA.Sched Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.Multiscale Anderson3D.VarStep
open Anderson3D.PrefixTree Anderson3D.PrefixCommit Anderson3D.PrefixLim Anderson3D.PrefixStage Anderson3D.AugSweep
open Anderson3D.GapCRow Anderson3D.GapCCore Anderson3D.GapAReset2
open AndersonTools

noncomputable section

/-- **The start of the resets.** -/
theorem start_le {κ : ℝ} (hκ : 0 < κ) (N : ℕ) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ {P : ScaleParams} (H : HorizonConfig P) (Cθ : ℝ), Cθ ≤ N →
    ∀ s : ℕ, H.clock (s + 1) ≤ t₀ →
      budget3 H exp3 Cθ s + precBd H s + 2 * H.clock s ^ (5000 : ℕ) ≤ κ / Real.log (2 / H.clock (s + 1)) := by
  obtain ⟨t₀, h0, h4, h⟩ := exists_start_clockA (Cθ := (N : ℝ) + 52) exp3_pos exp3_le (by positivity) hκ
  refine ⟨t₀, h0, fun {P} H Cθ hC s hs => ?_⟩
  have hu0 := H.clock_pos (s + 1)
  refine le_trans ?_ (h _ hu0 hs)
  have hv0 := H.clock_pos s
  have hv1 := H.clock_le_one s
  have hu1 := H.clock_le_one (s + 1)
  have hq := P.hq_lo
  have hvu : H.clock s ≤ 4 / 3 * H.clock (s + 1) := by rw [H.clock_succ]; nlinarith
  have hℓ := log_two_div_ge hu0 hu1
  have hx : H.clock (s + 1) ≤ H.clock (s + 1) ^ exp3 := by
    conv_lhs => rw [← Real.rpow_one (H.clock (s + 1))]
    exact Real.rpow_le_rpow_of_exponent_ge hu0 hu1 exp3_le_one
  have p1 : H.clock s ^ (5000 : ℕ) ≤ H.clock s ^ (2 : ℕ) := pow_le_pow_of_le_one hv0.le hv1 (by norm_num)
  have p2 : H.clock (s + 1) ^ (5000 : ℕ) ≤ H.clock (s + 1) ^ (2 : ℕ) := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have p3 : 0 ≤ H.clock (s + 1) ^ (5000 : ℕ) := pow_nonneg hu0.le _
  unfold budget3 precBd
  generalize H.clock s ^ (5000 : ℕ) = A at *
  generalize H.clock (s + 1) ^ (5000 : ℕ) = B at *
  generalize Real.log (2 / H.clock (s + 1)) = ℓ at *
  generalize H.clock (s + 1) ^ exp3 = x at *
  generalize H.clock (s + 1) = u at *
  generalize H.clock s = v at *
  have q1 : v ^ 2 ≤ 16 / 9 * u ^ 2 := by nlinarith
  have q2 : u ^ 2 ≤ x := by nlinarith
  have q3 : x ≤ 2 * (x * ℓ) := by nlinarith
  have q4 : 0 ≤ x * ℓ := by nlinarith
  have q5 : Cθ * (x * ℓ) ≤ N * (x * ℓ) := mul_le_mul_of_nonneg_right hC q4
  linarith

variable {a b : ℝ}

/-- **`ResetGood` along the run**, for all members with small first clock. -/
theorem exists_good (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : ∃ C_met c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∃ τ : ℕ → ℝ, (∀ N, 0 < τ N) ∧
    ∀ {D N : ℕ} {β σ t₁ : ℝ}, t₁ ≤ τ N → ∀ (x : Mem ha hab hb D N β σ t₁) (i : Fin x.z.H.m) (Cu : Torus3D x.z.H.L → Finset ℝ)
      (r : ℝ → Torus3D x.z.H.L → SRec), NodeConst Cu r →
      4 * (Nat.ceil (2 * (C_met * x.z.H.clock (i.val + 1) ^ (-(103 / 100 : ℝ)))) + 2) + 2 < x.z.H.L →
      (∀ d : ℝ, budget3 x.z.H exp3 x.c.k.Cθ i + precBd x.z.H i + 2 * x.z.H.clock i ^ (5000 : ℕ) ≤ d →
        ∃ F : Finset ℝ, ∀ E ∈ Ioo (bandU a b) (bandV a b), E ∉ F → ∃ S,
          ResetRoot x.z.P.c_r x.z.P.c_A (diagC x.z.P) x.z.P.C_A x.z.P.M_aux x.z.P.C_r x.z.P.ρ_shift x.z.P.C_met x.z.P.c_ell d
            (x.z.H.clock (i.val + 1)) (r E) E S) →
      ∀ e ∈ Ioo (bandU a b) (bandV a b), ResetGood c c' (C_met * x.z.H.clock (i.val + 1) ^ (-(103 / 100 : ℝ))) x.z.H.κ x.c.D
        (x.c.k.q * crB a b) (x.z.H.clock (i.val + 1)) (r e) e := by
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : ScaleParams, P₀ = bandRef ha hab hb (7 / 8) (by norm_num) (by norm_num) 4096 (by norm_num) :=
    ⟨_, rfl⟩
  obtain ⟨κ, t₀, hκ, ht₀, -, H⟩ := exists_resetGood P₀.c_r P₀.c_A (diagC P₀) P₀.C_A P₀.M_aux P₀.C_r P₀.ρ_shift P₀.C_met P₀.c_ell
    P₀.hcr_pos P₀.hcA_pos (diagC_pos P₀).le (P₀.hcA_pos.le.trans P₀.hcA_le) P₀.hMaux_pos.le (P₀.hcr_pos.le.trans P₀.hcr_le)
    (by linarith [P₀.hρ_lo]) P₀.hρ_lt1 P₀.hCmet_pos.le P₀.hcell_pos
  choose T hT0 hT using fun N => start_le hκ N
  refine ⟨P₀.C_met, P₀.c_r / 2, P₀.c_ell, by have := P₀.hcr_pos; positivity, P₀.hcell_pos, fun N => min t₀ (T N),
    fun N => lt_min ht₀ (hT0 N), ?_⟩
  intro D N β σ t₁ hτ x i Cu r hC hL hroot e he
  have hclk : x.z.H.clock (i.val + 1) ≤ min t₀ (T N) := (GapC.clock_le_zero x.z.H _).trans (x.clock_le.trans hτ)
  have hCθ : x.c.k.Cθ ≤ N := x.unif.nums _ (by simp [numbers])
  obtain ⟨F, hF⟩ := hroot _ (hT N x.z.H x.c.k.Cθ hCθ i (hclk.trans (min_le_right _ _)))
  have e1 : x.z.P.c_r = P₀.c_r := by rw [hP₀]; rfl
  have e2 : x.z.P.c_A = P₀.c_A := by rw [hP₀]; rfl
  have e3 : x.z.P.C_A = P₀.C_A := by rw [hP₀]; rfl
  have e4 : x.z.P.M_aux = P₀.M_aux := by rw [hP₀]; rfl
  have e5 : x.z.P.C_r = P₀.C_r := by rw [hP₀]; rfl
  have e6 : x.z.P.ρ_shift = P₀.ρ_shift := by rw [hP₀]; rfl
  have e7 : x.z.P.C_met = P₀.C_met := by rw [hP₀]; rfl
  have e8 : diagC x.z.P = diagC P₀ := by unfold diagC; rw [e5, e2]
  have e9 : x.z.P.c_ell = P₀.c_ell := by rw [hP₀]; rfl
  have e10 : crB a b = P₀.c_r := by rw [hP₀]; rfl
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9] at hF
  have hcr := crB_pos ha hab hb
  have hq0 : 0 < x.c.k.q := by linarith [x.c.k.hq_lo]
  refine H x.c.D (x.c.k.q * crB a b) (mul_pos hq0 hcr) ?_ x.z.H.κ x.z.H.L (by have := x.z.H.hL_ge8; omega) _ (x.z.H.clock_pos _)
    (hclk.trans (min_le_left _ _)) hL Cu r hC F hF e he
  rw [← e10]
  exact mul_le_of_le_one_left hcr.le x.c.k.hq_lt1.le

section Keeps

variable {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **A stored reset of the run keeps the form of the state.** -/
theorem exists_keeps (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : ∃ τ : ℕ → ℝ, (∀ N, 0 < τ N) ∧
    ∀ {D N : ℕ} {β σ t₁ : ℝ}, t₁ ≤ τ N → ∀ {qs : ℝ} {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} [∀ κ, NeBot (l κ)],
      Approach l C qs → ∀ s : ℕ, ∃ r₀ : ℕ, ∀ (g : SRec → SRec),
        (∀ {C : Set ℝ} (r : ℝ → Mem ha hab hb D N β σ t₁ → SRec), RecOn l C r → RecOn l C fun κ x => g (r κ x)) →
        ∀ (ω : Smp ha hab hb D N β σ t₁) (p : ∀ (_ : ℝ) (x : Mem ha hab hb D N β σ t₁), Pr x.d.H) (M : ℕ),
        (∀ κ ∈ C, ∀ᶠ x in l κ, ∀ d : ℝ, budget3 x.z.H exp3 x.c.k.Cθ (stg s x) + precBd x.z.H (stg s x) +
            2 * x.z.H.clock (stg s x) ^ (5000 : ℕ) ≤ d →
          ∃ F : Finset ℝ, ∀ E ∈ Ioo (bandU a b) (bandV a b), E ∉ F → ∃ S,
            ResetRoot x.z.P.c_r x.z.P.c_A (diagC x.z.P) x.z.P.C_A x.z.P.M_aux x.z.P.C_r x.z.P.ρ_shift x.z.P.C_met x.z.P.c_ell d
              (x.z.H.clock ((stg s x).val + 1)) (fun y => g ((p κ x).2 E y)) E S) →
        St l C M p → St l C (M + r₀) fun κ x => stepPair ((resetLoc x.d.H.L x.d.H.κ x.d.p.D (x.d.p.q * crB a b)
          (x.d.H.clock ((stg s x).val + 1))).layer x.d.Om g) (bandU a b) (bandV a b) (ω κ x) (p κ x) := by
  obtain ⟨C_met, c, c', hc, hc', τ, hτ0, H⟩ := exists_good ha hab hb
  refine ⟨τ, hτ0, ?_⟩
  intro D N β σ t₁ hτ qs l C _ h s
  obtain ⟨R, _, hR⟩ := h.size (s + 1) (r := .pow 1 4 0) (by simp [runSizes])
  obtain ⟨M₁, _, hM₁⟩ := h.size (s + 1) (r := .log 8000 2) (by simp [runSizes])
  obtain ⟨M₂, _, hM₂⟩ := h.size (s + 1) (r := .log D 2) (by simp [runSizes])
  obtain ⟨K, _, hK⟩ := h.size (s + 1) (r := .pow (12 / crB a b) 6001 1) (by simp [runSizes])
  refine ⟨(M₁ * M₂ + 1) * R + 1, fun g hg ω p M hroot hp => ?_⟩
  have hT0 := h.clock_lim_pos (s + 1)
  have hclk : ∀ κ ∈ C, Tendsto (fun x : Mem ha hab hb D N β σ t₁ => x.d.H.clock ((stg s x).val + 1)) (l κ)
      (𝓝 (σ ^ 2 * qs ^ (s + 1))) := fun κ hκ =>
    (h.clock hκ (s + 1)).congr' ((h.stg_ev s hκ).mono fun x hx => by beta_reduce; rw [hx])
  generalize σ ^ 2 * qs ^ (s + 1) = T at hT0 hclk
  have hlow : ∀ κ ∈ C, ∀ᶠ x in l κ, T / 2 ≤ x.d.H.clock ((stg s x).val + 1) := fun κ hκ =>
    (hclk κ hκ).eventually_const_le (by linarith)
  have hband := PrefixZero.band_lt ha hab hb
  refine resetLoc_state (R := R) (M := M₁ * M₂) (W := Far M) (o := fun _ _ => 0) (τ := fun _ _ => 0)
    ⟨hband.2.2, PrefixZero.countable_cutSet _ _, PrefixZero.left_mem_cutSet _ _, PrefixZero.right_mem_cutSet _ _,
      fun _ h1 _ h2 => PrefixZero.half_mem_cutSet h1 h2⟩
    (PrefixZero.meshSet_subset_cutSet _ _) (by linarith [hband.1]) (by linarith [hband.2.1]) h.L h.kap
    (TameOn.of_tendsto hclk) (fun κ hκ => ⟨T / 2, by positivity, hlow κ hκ⟩) (fun κ hκ => ?_) (fun κ hκ => ?_) ?_ hg hp
    (fun z hz w hw => far_of_dZ hz hw) fun κ hκ => ⟨c, hc, c', hc', ?_⟩
  · filter_upwards [hR κ hκ, h.stg_ev s hκ] with x e1 e2
    rw [e2, resetRad_eq (q := x.q) (x.d.H.clock_pos _)]; exact e1.1
  · filter_upwards [hM₁ κ hκ, hM₂ κ hκ, h.stg_ev s hκ] with x e1 e2 e3
    have h1 : x.d.p.D = (D : ℝ) := x.depth
    rw [e3, h1, resetDepth_eq (q := x.q), e1.1, e2.1]
  · refine (stableOn_const K).congr fun κ hκ => ?_
    filter_upwards [hK κ hκ, h.stg_ev s hκ] with x e1 e2
    rw [e2]
    exact e1.1.symm.trans (resetK_eq (x.d.H.clock_pos _) x.hq.1 (crB_pos ha hab hb)).symm
  · filter_upwards [hroot κ hκ, hp.const κ hκ, hlow κ hκ,
      (h.L κ hκ).eventually_gt_atTop (4 * (Nat.ceil (2 * (|C_met| * (T / 2) ^ (-(103 / 100 : ℝ)))) + 2) + 2)] with x h1 h2 h3 h4
    have hsize : 4 * (Nat.ceil (2 * (C_met * x.z.H.clock ((stg s x).val + 1) ^ (-(103 / 100 : ℝ)))) + 2) + 2 < x.z.H.L := by
      refine lt_of_le_of_lt ?_ h4
      have h5 : x.z.H.clock ((stg s x).val + 1) ^ (-(103 / 100 : ℝ)) ≤ (T / 2) ^ (-(103 / 100 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by norm_num)
      have h6 : 0 ≤ x.z.H.clock ((stg s x).val + 1) ^ (-(103 / 100 : ℝ)) := Real.rpow_nonneg (x.z.H.clock_pos _).le _
      have h7 : C_met * x.z.H.clock ((stg s x).val + 1) ^ (-(103 / 100 : ℝ)) ≤ |C_met| * (T / 2) ^ (-(103 / 100 : ℝ)) :=
        mul_le_mul (le_abs_self _) h5 h6 (abs_nonneg _)
      have h8 := Nat.ceil_mono (mul_le_mul_of_nonneg_left h7 zero_le_two)
      omega
    exact ⟨_, hsize, H hτ x (stg s x) (p κ x).1 (fun E y => g ((p κ x).2 E y)) (fun y E E' hc => congrArg g (h2 y E E' hc)) hsize h1⟩

section Abstract

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} {PrivVal : PrivCoord → Type}
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val} (RL : RunLoc sch)
  (ω : FullOmega H.L H.m PrivCoord PrivVal) (i : Fin H.m)

lemma rec_of_swept {n : ℕ} (hn : i.val = n) {p : Pr H}
    (hp : p = sweepPre (RL.sweep i) P.u P.v ω (runPair RL P.u P.v ω n) (sch i).order.length) (E : ℝ) :
    (fun y => promote (p.2 E y)) = sweepRec RL ω i E := by subst hn hp; rfl

lemma rec_of_cleared {n : ℕ} (hn : i.val = n) {p : Pr H}
    (hp : p = stepPair (clearLayer (RL.clear i)) P.u P.v ω (stepPair ((RL.reset1 i).layer _ promote) P.u P.v ω
      (sweepPre (RL.sweep i) P.u P.v ω (runPair RL P.u P.v ω n) (sch i).order.length))) (E : ℝ) :
    p.2 E = clearRec RL ω i E := by subst hn hp; rfl

end Abstract

/-- The records before the first reset are those of the run, if `s` is a stage of the horizon. -/
lemma sweptAt_rec {D N : ℕ} {β σ t₁ : ℝ} (ω : Smp ha hab hb D N β σ t₁) {s : ℕ} (κ : ℝ) (x : Mem ha hab hb D N β σ t₁)
    (hs : (stg s x).val = s) (E : ℝ) : (fun y => promote ((sweptAt ω s κ x).2 E y)) =
      sweepRec (P := x.z.P) (H := x.z.H) (RL3 x.z (stdT x.c.k x.c.D x.z)) (ω κ x) (stg s x) E :=
  rec_of_swept (P := x.z.P) (H := x.z.H) (RL3 x.z (stdT x.c.k x.c.D x.z)) (ω κ x) (stg s x) hs (p := sweptAt ω s κ x) rfl E

/-- The records before the second reset are those of the run, if `s` is a stage of the horizon. -/
lemma clrAt_rec {D N : ℕ} {β σ t₁ : ℝ} (ω : Smp ha hab hb D N β σ t₁) {s : ℕ} (κ : ℝ) (x : Mem ha hab hb D N β σ t₁)
    (hs : (stg s x).val = s) (E : ℝ) :
    (clrAt ω s κ x).2 E = clearRec (P := x.z.P) (H := x.z.H) (RL3 x.z (stdT x.c.k x.c.D x.z)) (ω κ x) (stg s x) E :=
  rec_of_cleared (P := x.z.P) (H := x.z.H) (RL3 x.z (stdT x.c.k x.c.D x.z)) (ω κ x) (stg s x) hs (p := clrAt ω s κ x) rfl E

/-- **Layers 5 and 6: the first reset.** -/
theorem resetInput₁ (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : ResetInput₁ ha hab hb := by
  obtain ⟨τ, hτ, H⟩ := exists_keeps ha hab hb
  refine ⟨fun _ N => τ N, fun _ N => hτ N, fun {D N β σ t₁} ht qs l C _ h s => ?_⟩
  obtain ⟨r, hr⟩ := H ht h s
  refine ⟨r, fun ω ξ _ M hp => ?_⟩
  exact hr promote (fun _ h => recOn_promote h) ω (sweptAt ω s) M
    (fun κ hκ => (h.stg_ev s hκ).mono fun x hx d hd => by
      simp only [sweptAt_rec ω κ x hx]
      exact run_firstRoot x.extra.viol x.z (ω κ x) (stg s x) hd) hp

/-- **Layers 5 and 6: the second reset.** -/
theorem resetInput₂ (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : ResetInput₂ ha hab hb := by
  obtain ⟨τ, hτ, H⟩ := exists_keeps ha hab hb
  refine ⟨fun _ N => τ N, fun _ N => hτ N, fun {D N β σ t₁} ht qs l C _ h s => ?_⟩
  obtain ⟨r, hr⟩ := H ht h s
  refine ⟨r, fun ω ξ _ M hp => ?_⟩
  refine hr id (fun _ h => h) ω (clrAt ω s) M (fun κ hκ => ?_) hp
  filter_upwards [h.clear_ev s hκ, h.stg_ev s hκ] with x h1 h2 d hd
  simp only [id, clrAt_rec ω κ x h2]
  refine run_secondRoot x.extra.viol x.z (ω κ x) (stg s x) (by rw [h2]; exact h1) (le_trans ?_ hd)
  have h3 := pow_nonneg (x.z.H.clock_pos (stg s x)).le (5000 : ℕ)
  have h4 := pow_nonneg (x.z.H.clock_pos ((stg s x).val + 1)).le (5000 : ℕ)
  unfold precBd
  linarith

end Keeps

end

end Anderson3D.PrefixReset
