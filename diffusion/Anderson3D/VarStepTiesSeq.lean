import Anderson3D.VarStepTies
import Anderson3D.VarStepData
import Anderson3D.VarStepBasic
import Anderson3D.VarStepFactor

/-!
# The order of choices with the excluded steps and the excluded factors

* `runSizes a b σ D` : the clock-dependent sizes in the rules of the stored run. They depend on the
  band, on `σ` and on the depth `D` of the resets only. The lemmas `*_eq` identify the rounded sizes of the rules.
* `exists_horSeq_avoid` : the order of all choices. First the depth `D`, the common bound `N`, the interval of steps and a meagre
  set `Z`; then `t₁` and `σ`; then a countable set `E` of steps and `q* ∉ Z ∪ E`; then, for countably many quantities which are tame
  along `(q, m, L) → (q*, ∞, ∞)`, a countable set `T` of factors, and a factor outside `T`. `E` and `T` are given **before** the
  constants of the estimates, the steps `q_n`, the numbers of stages and the volumes, and the conclusions hold for **every** sequence
  of horizons that is chosen afterwards: the rounded sizes, their comparisons with integers and the test `t^a < λ` are eventually
  constant at every stage, and the quantities converge to limits which are the same for all sequences.
-/

namespace Anderson3D.VarStep

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.HeatExec
open AndersonTools Anderson3D.PrefixTree

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- Bound `C_in` of the heat input, a function of `σ`. -/
def heatCin (σ : ℝ) : ℝ := max 12 (max (24 + 2 * (4 * stage0MR)) (σ + 1))

/-- **The clock-dependent sizes in the rules.** -/
def runSizes (a b σ : ℝ) (D : ℕ) : List Size :=
  [.pow 1 6 0, .pow 1 5 0, .pow 1 Freedman.uPar 0, .pow 10 Freedman.chiPar 0,
    .pow (12 / crB a b) 6001 1, .pow 1 4 0, .log 8000 2, .log D 2,
    .log 4 (Real.exp 1), .pow (heatCin σ) 6040 0, .pow 4 80 0, .pow 1 (1 + Freedman.ehPar) 0, .pow 1 8 0, .pow 8 4 0,
    .pow 2 4 0, .pow 1 10 0, .pow 1 (4 / 1000) 0, .pow 1 (5 / 1000) 0, .pow 1 (1 / 10 ^ 9) 0, .pow 1 Freedman.nuPar 0]

lemma runSizes_pos (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (σ : ℝ) {D : ℕ} (hD : 0 < D) : ∀ r ∈ runSizes a b σ D, r.Pos := by
  have h1 := crB_pos ha hab hb
  have h2 : 0 < heatCin σ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h3 : (0 : ℝ) < D := Nat.cast_pos.2 hD
  intro r hr
  simp only [runSizes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Size.Pos] <;> refine ⟨?_, ?_⟩ <;>
    first | positivity | exact Freedman.uPar_pos | exact Freedman.chiPar_pos | exact Freedman.nuPar_pos | (unfold Freedman.ehPar; norm_num)

section Identify

variable {P : ScaleParams} (H : HorizonConfig P) (q : ℝ) (j : ℕ)

lemma side_eq : side H j = ⌈(Size.pow 1 6 0).eval q (H.clock j)⌉₊ := by simp [side, Size.eval]
lemma buf5_eq : buf5 H j = ⌈(Size.pow 1 5 0).eval q (H.clock j)⌉₊ := by simp [buf5, Size.eval]
lemma cascR_eq (B : ℕ) : GapA.Sched.cascR H j B = (B + 1) * ⌈(Size.pow 1 Freedman.uPar 0).eval q (H.clock j)⌉₊ := by
  simp [GapA.Sched.cascR, Size.eval]

lemma R0_eq {s l : ℕ} (T : OrdinaryTile.TileConfig P H s l) : T.R0 = ⌈(Size.pow 1 Freedman.uPar 0).eval q T.t⌉₊ := by
  simp [OrdinaryTile.TileConfig.R0, Size.eval]
lemma Ralarm_eq {s l : ℕ} (T : OrdinaryTile.TileConfig P H s l) : T.Ralarm = ⌈(Size.pow 10 Freedman.chiPar 0).eval q T.t⌉₊ := by
  simp [OrdinaryTile.TileConfig.Ralarm, Size.eval]

variable {t : ℝ}

lemma resetK_eq (ht : 0 < t) {q c : ℝ} (hq : 0 < q) (hc : 0 < c) : resetK (q * c) t = ⌈(Size.pow (12 / c) 6001 1).eval q t⌉₊ := by
  have h : t ^ (-6001 : ℝ) = (t * t ^ (6000 : ℕ))⁻¹ := by
    rw [Real.rpow_neg ht.le, show (6001 : ℝ) = ((6001 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ']
  simp only [resetK, Size.eval]
  rw [h]
  congr 1
  have := pow_pos ht 6000
  generalize t ^ 6000 = y at *
  field_simp
  norm_num

lemma resetRad_eq (ht : 0 < t) : resetRad t = ⌈(Size.pow 1 4 0).eval q t⌉₊ := by
  have h : t ^ (-4 : ℝ) = (t⁻¹) ^ 4 := by
    rw [Real.rpow_neg ht.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
  simp [resetRad, Size.eval, h]

lemma resetDepth_eq (D : ℕ) : resetDepth D t = ⌈(Size.log 8000 2).eval q t⌉₊ * ⌈(Size.log D 2).eval q t⌉₊ := rfl

lemma clearingRConn_eq : clearingRConn t = ⌊(Size.pow 1 8 0).eval q t⌋₊ := by simp [clearingRConn, Size.eval]
lemma clearingRInner_eq : clearingRInner t = ⌈(Size.pow 8 4 0).eval q t⌉₊ := by simp [clearingRInner, Size.eval]

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

lemma J_max_eq : ctx.J_max = ⌈(Size.log 4 (Real.exp 1)).eval q ctx.D.inp.t⌉₊ + 4 := by
  have h := ctx.D.inp.ht_pos
  simp only [HeatExecCtx.J_max, Size.eval, Replay.logClock]
  rw [Real.log_div (Real.exp_pos 1).ne' h.ne', Real.log_exp, Real.log_div one_ne_zero h.ne', Real.log_one, zero_sub, sub_eq_add_neg]

lemma M_init_eq {σ : ℝ} (h : ctx.D.C_in = heatCin σ) :
    ctx.M_init = ⌈(Size.pow (heatCin σ) 6040 0).eval q ctx.D.inp.t⌉₊ + 1 := by simp [HeatExecCtx.M_init, Size.eval, h]
lemma M_child_eq : ctx.M_child = ⌈(Size.pow 4 80 0).eval q ctx.D.inp.t⌉₊ + 1 := by simp [HeatExecCtx.M_child, Size.eval]
lemma heatN_eq : ctx.N = ⌊(Size.pow 1 (1 + Freedman.ehPar) 0).eval q ctx.D.inp.t⌋₊ := by
  simp only [HeatExecCtx.N, Size.eval, pow_zero, div_one, one_mul]

/-- The bound of the heat input in the runs. -/
lemma heatEntryCin_eq {k : Consts3 ha hab hb} (z : Hz k) : heatEntryCin z.P = heatCin z.σ := rfl

end Identify

namespace HorSeq

variable {X : Extra ha hab hb} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ} (S : HorSeq X D N β qs σ t₁ kf M)

lemma clock_eqM (n j : ℕ) : (S.z n).H.clock j = Replay.clockM σ (S.c n).k.q (S.z n).H.m j := S.clock_eq n j

lemma lam_eq (n : ℕ) : (S.z n).H.lam = Real.sqrt (Replay.lambdaSq σ (S.c n).k.q (S.z n).H.m) := by
  have h : ∀ s : ℝ, (S.z n).σ = s → (S.z n).H.lam = Real.sqrt (Replay.lambdaSq s (S.c n).k.q (S.z n).H.m) := by
    rintro s rfl; rfl
  exact h σ (S.sigma n)

/-- The sides tend to infinity. -/
lemma L_lim : Tendsto (fun n => (S.z n).H.L) atTop atTop := by
  refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono (fun n => ?_) S.side_big)
  have h1 := (S.z n).H.clock_pos (S.z n).H.m
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ h1.le ((S.z n).H.clock_le_one _))

end HorSeq

/-- **The order of all choices, with the excluded steps `E` and the excluded factors `T`.** -/
theorem exists_horSeq_avoid {ι : Type*} [Countable ι] {X : Extra ha hab hb} (hX : Source X) {w : ℝ} (hw : 0 < w)
    {Y : ι → Extra ha hab hb} (hmono : ∀ i c R {N N' : ℕ}, N ≤ N' → Y i c R N → Y i c R N')
    (hY : ∀ c R N, X c R N → ∀ i, ∃ N', Y i c R N') :
    ∃ (D N : ℕ) (α β : ℝ), α < β ∧ 3 / 4 < α ∧ 1 - w < α ∧ β < 1 ∧ ∃ Z : Set ℝ, IsMeagre Z ∧
      ∀ t₁ : ℝ, 0 < t₁ → ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₁ →
        ∃ E : Set ℝ, E.Countable ∧ (∃ qs ∈ Ioo α β, qs ∉ Z ∧ qs ∉ E) ∧ ∀ qs ∈ Ioo α β, qs ∉ Z → qs ∉ E →
          -- sizes without the factor
          (∀ (kf : Factor) (M : Set ℝ) (S : HorSeq X D N β qs σ t₁ kf M) (j : ℕ),
            (∀ r ∈ runSizes a b σ D, ∃ c d : ℤ, ∀ᶠ n in atTop, let y := r.eval (S.c n).k.q ((S.z n).H.clock j)
              ⌈y⌉ = c ∧ ⌊y⌋ = d ∧
                ∀ i : ℤ, ((i : ℝ) ≤ y ↔ i ≤ d) ∧ (y ≤ i ↔ c ≤ i) ∧ ((i : ℝ) < y ↔ i < c) ∧ (y < i ↔ d < i)) ∧
            ∃ p : Prop, ∀ᶠ n in atTop, ((S.z n).H.clock j ^ Freedman.aPar < (S.z n).H.lam ↔ p)) ∧
          -- tests with the factor
          ∀ {I : Type} [Countable I] {V : I → Type} [∀ i, TopologicalSpace (V i)] {F : ∀ i, ℝ → ℝ × ℕ × ℕ → V i},
            (∀ i, TameOn (fun _ => horLim qs) (Ioo (15 / 16) 1) (F i)) →
            ∃ T : Set ℝ, T.Countable ∧ (∃ kf : Factor, kf.val ∈ Ioo (15 / 16 : ℝ) 1 ∧ kf.val ∉ T) ∧
              ∀ kf : Factor, kf.val ∈ Ioo (15 / 16 : ℝ) 1 → kf.val ∉ T → ∃ y : ∀ i, V i, ∀ M : Set ℝ, M.Countable →
                (∃ S : HorSeq X D N β qs σ t₁ kf M, ∀ i, ∃ N', ∀ n, Y i (S.c n) (S.R n) N') ∧
                ∀ (S : HorSeq X D N β qs σ t₁ kf M) (i : I),
                  Tendsto (fun n => F i kf.val ((S.c n).k.q, (S.z n).H.m, (S.z n).H.L)) atTop (𝓝 (y i)) := by
  obtain ⟨D, N, α, β, hD, h1, h2, h3, h4, Z, hZ, H⟩ := exists_horSeq_list hX hw hmono hY
  refine ⟨D, N, α, β, h1, h2, h3, h4, Z, hZ, fun t₁ ht₁ => ?_⟩
  obtain ⟨σ₁, hσ₁, H'⟩ := H t₁ ht₁
  refine ⟨min σ₁ 1, lt_min hσ₁ one_pos, fun σ hσ0 hσ => ?_⟩
  have hσa := hσ.trans_le (min_le_left _ _)
  have hσb := hσ.trans_le (min_le_right _ _)
  obtain ⟨E, hE, hE'⟩ := exists_avoid_q (r := fun i => (runSizes a b σ D).get i)
    (fun i => runSizes_pos ha hab hb σ hD _ (List.get_mem _ i)) hσ0 hσb Freedman.aPar_pos (by unfold Freedman.aPar; norm_num)
  refine ⟨E, hE, exists_step_avoid h1 hZ hE, fun qs hqs hqZ hqE => ⟨fun kf M S j => ?_, ?_⟩⟩
  · have h01 : qs ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hqs.1], hqs.2.trans h4⟩
    obtain ⟨g1, g2⟩ := hE' qs h01 hqE S.q_lim S.m_lim j
    simp only [← S.clock_eqM, ← S.lam_eq] at g1 g2
    refine ⟨fun r hr => ?_, g2⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hr
    exact g1 i
  · intro I _ V _ F hF
    obtain ⟨T, hT, ⟨κ, hκ, hκT⟩, hy⟩ := exists_avoid_kappa hF
    refine ⟨T, hT, ⟨⟨κ, hκ.1.le, hκ.2.le⟩, hκ, hκT⟩, fun kf hk hkT => ?_⟩
    obtain ⟨y, hy⟩ := hy kf.val hk hkT
    exact ⟨y, fun M hM => ⟨H' σ hσ0 hσa qs hqs hqZ kf M hM, fun S i => hy S.q_lim S.m_lim S.L_lim i⟩⟩

end

end Anderson3D.VarStep
