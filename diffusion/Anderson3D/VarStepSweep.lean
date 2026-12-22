import Anderson3D.VarStepList
import Anderson3D.VarStepAug
import Anderson3D.AugSweepStmt
import Anderson3D.AugRunFull
import Anderson3D.AugRunEner

/-!
# The sweep estimate with one constant for each list of shapes along the sequence of horizons

* `source_full` : constants with all properties of `exists_fullRows`, `FinKer`, `FinPstep`, `FinAffine` and small slots exist at every large step and every large depth.
* `SweepAt V sh C` : the statement of `SweepEstimate V` for one list of shapes and one constant (`sweepEstimate_iff`).
* **`exists_horSeq_sweep`** : if `SweepEstimate V` holds for all constants, there are sequences of horizons on which every list
  of shapes has one constant for all members. This is the quantifier order of `Diffu.Rows.main` and `Rows.square`.
-/

namespace Anderson3D.VarStep

open scoped BigOperators Matrix
open Set Filter Topology
open Anderson3D.StageState Anderson3D.GapA.Exec Anderson3D.GapAL
open Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep
open Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **All properties of the finished run** in `exists_fullRows` (`AugRunFull.lean`), and small slots. `FinR2`, `FinR8` are fields of
`ViolRows`, and `finR9` holds for all constants. The constant of the tails is at most `N`; the kernel of squares, the weights and the
energy comparison (`FinKer`, `FinPstep`, `FinAffine`) have the number `N` itself. -/
structure FullRows (c : Consts4 ha hab hb) (N : ℕ) : Prop where
  viol : ViolRows c
  slots : SmallSlots c
  stored : FinStored c
  tail : ∃ C : ℝ, 1 ≤ C ∧ C ≤ N ∧ FinTail C c.k
  exact : FinExact c.k
  ker : FinKer N c.k
  pstep : FinPstep N c.k
  affine : FinAffine N c.k

/-- `FullRows` as a condition on the constants. -/
abbrev fullExtra (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : Extra ha hab hb := fun c _ N => FullRows c N

/-- **Constants with all properties of the finished run, at every large step and every large depth.** It is `exists_fullRows` with
the step and the depth given, instead of one step chosen by the theorem. -/
theorem source_full (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : Source (fullExtra ha hab hb) := by
  have h0 : (0 : ℝ) ≤ 2 * stage0Csp := mul_nonneg zero_le_two stage0Csp_nn
  have hCp : 1 ≤ cPre4 a b 1 (2 * stage0Csp) :=
    (cPre3_ge_one ha hab hb zero_le_one h0).trans (cPre3_le_cPre4 ha hab hb _ _)
  refine source_of_violRows ha hab hb _ (fun _ => 0) zero_lt_one fun q D h1 _ h2 _ => ?_
  obtain ⟨t₀, ℓ₀, p1, p2, p3⟩ := exists_slotSmall (bandRef ha hab hb q h1 h2 4096 (by norm_num)) Freedman.BPar hCp
  obtain ⟨ℓ₁, Ex₁, r1, r2, r3⟩ := exists_entryRow ha hab hb q h1 h2 h0 le_rfl
  obtain ⟨C, ℓ₂, Ex₂, s0, s1, s2, s3⟩ := exists_finTail ha hab hb q h1 h2 h0 le_rfl
  obtain ⟨t₁, u1, u2⟩ := exists_finExact ha hab hb q h1 h2
  obtain ⟨ℓ₃, Ex₃, v1, v2, v3⟩ := exists_finKer ha hab hb q h1 h2 h0 le_rfl
  have small : ∀ {x : ℝ}, 0 < x → ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ x := fun hx =>
    Filter.mem_of_superset (Ioc_mem_nhdsGT hx) fun _ h => h.2
  refine ⟨1, fun _ _ _ _ => min ℓ₀ (min ℓ₁ (min ℓ₂ ℓ₃)), fun _ _ _ _ t => (t ≤ t₀ ∧ t ≤ t₁) ∧ Ex₁ t ∧ Ex₂ t ∧ Ex₃ t, one_pos,
    fun _ _ _ _ => lt_min p2 (lt_min r1 (lt_min s1 v1)), fun _ _ _ _ => ((small p1).and (small u1)).and (r2.and (s2.and v2)),
    fun c R c1 _ c3 c4 _ V hz => ?_⟩
  subst c1
  have l0 := fun z => (hz z).1.trans (min_le_left _ _)
  have l1 := fun z => (hz z).1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l2 := fun z => (hz z).1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have l3 := fun z => (hz z).1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge C
  obtain ⟨N₁, hN₁⟩ := v3 c.k rfl c3 fun z => ⟨l3 z, fun s => ((hz z).2.2 s).2.2.2⟩
  obtain ⟨N₂, hN₂⟩ := exists_finPstep c.k
  obtain ⟨N₃, hN₃⟩ := exists_finAffine c.k
  refine ⟨max (max N₀ N₁) (max N₂ N₃), fun N hN => ?_⟩
  have m0 : N₀ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have m1 : N₁ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have m2 : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have m3 : N₃ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  refine ⟨V, fun z s i => ?_, ?_, ⟨C, s0, hN₀.trans (by exact_mod_cast m0), s3 c.k rfl c3 fun z =>
    ⟨l2 z, fun s => ((hz z).2.2 s).2.2.1⟩⟩, u2 c.k rfl fun z s => ((hz z).2.2 s).1.2, hN₁ N m1, hN₂ N m2, hN₃ N m3⟩
  · rw [c4]
    exact p3 (P := z.P) rfl (z.I.cfg s i false) le_rfl ((hz z).2.2 s).1.1 (l0 z)
  · intro z L h1 h2 h3 h4 h5 G ω n hn E hE hc
    have W := run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc
    have q0 := stdT_level c.k z
    exact r3 c.k rfl c3 z _ _ _ q0.1 q0.2 (l1 z) (fun s => ((hz z).2.2 s).2.1) h1 h2 ω ⟨n, hn⟩ _ _ W.buf E hE W.off

variable {c : Consts4 ha hab hb}

/-- The sweep estimate for one list of shapes, with the constant `C`. -/
def SweepAt (V : ViolRows c) {k : ℕ} (sh : Fin k → Diffu.Shape) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (z : Hz c.k)
    {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ} {n₀ : ReplayNode z.H.L z.P.Nc z.H.m → ℕ}
    (G₀ : DagRow z (stdT c.k c.D z) N n₀) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS)
    (n : ℕ) (hn : n + 1 ≤ z.H.m), 1 ≤ n → z.H.clock n ^ Freedman.aPar < z.H.lam →
    ∃ X : z.Om → ℝ → ℝ, (∀ ω, Measurable (X ω)) ∧ ∀ E ∈ Ioo z.P.u z.P.v, E ∉ excE V z G₀ G →
      (∀ ω, StageErr z.P.q (z.H.clock n) (recOf ((runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E))
        (recOf ((runOf (V.rows z) G ω (n + 1) hn).state E)) sh (X ω E)) ∧
      ∀ A : Finset z.Om,
        ∑ ω ∈ A, (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).prob ω * X ω E ^ 2 ≤
          C ^ 2 * z.H.clock n ^ (2 * rateExp) *
            (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).eventProb A +
          C * z.H.clock n ^ (50 : ℝ)

lemma sweepEstimate_iff (V : ViolRows c) :
    SweepEstimate V ↔ (SmallSlots c → ∀ (k : ℕ) (sh : Fin k → Diffu.Shape), ∃ C : ℝ, SweepAt V sh C) := Iff.rfl

lemma SweepAt.mono {V : ViolRows c} {k : ℕ} {sh : Fin k → Diffu.Shape} {C C' : ℝ} (h : SweepAt V sh C) (hC : C ≤ C') :
    SweepAt V sh C' := by
  refine ⟨h.1.trans hC, fun z N n₀ G₀ G n hn h1 h2 => ?_⟩
  obtain ⟨X, k1, k2⟩ := h.2 z G₀ G n hn h1 h2
  refine ⟨X, k1, fun E hE hx => ⟨(k2 E hE hx).1, fun A => ((k2 E hE hx).2 A).trans ?_⟩⟩
  have h0 : 0 ≤ C := zero_le_one.trans h.1
  have ht := z.H.clock_pos n
  refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hC 2)
    (Real.rpow_nonneg ht.le _)) ?_) (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht.le _))
  exact Replay.FiniteProductSpace.eventProb_nonneg _ _

/-- **One constant for each list of shapes, for all horizons of the sequence.** The lists are countable; no bound for all lists
together is claimed. The set `Z` of excluded limits is meagre and is given before `σ` and `q*`; the bound for `σ` does not depend on `q*`. -/
theorem exists_horSeq_sweep (h : ∀ (c : Consts4 ha hab hb) (V : ViolRows c), (∃ C : ℝ, 1 ≤ C ∧ FinTail C c.k) →
    FinExact c.k → SweepEstimate V) {w : ℝ} (hw : 0 < w) :
    ∃ (D N : ℕ) (α β : ℝ), α < β ∧ 3 / 4 < α ∧ 1 - w < α ∧ β < 1 ∧ ∃ Z : Set ℝ, IsMeagre Z ∧
      ∀ t₁ : ℝ, 0 < t₁ → ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₁ → ∀ qs ∈ Ioo α β, qs ∉ Z →
        ∀ (kf : Factor) (M : Set ℝ), M.Countable →
          ∃ S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M,
            ∀ (k : ℕ) (sh : Fin k → Diffu.Shape), ∃ C : ℝ, ∀ n, SweepAt (S.extra n).viol sh C := by
  obtain ⟨D, N, α, β, -, h1, h2, h3, h4, Z, hZ, H⟩ := exists_horSeq_list (source_full ha hab hb) hw
    (Y := fun (i : Σ k : ℕ, Fin k → Diffu.Shape) c _ N => ∀ V : ViolRows c, SweepAt V i.2 N)
    (fun i c R N N' hN hY V => (hY V).mono (by exact_mod_cast hN))
    (fun c R N hX i => by
      obtain ⟨C, hC⟩ : ∃ C : ℝ, SweepAt hX.viol i.2 C := by
        obtain ⟨C, q1, -, q2⟩ := hX.tail
        exact h c hX.viol ⟨C, q1, q2⟩ hX.exact hX.slots i.1 i.2
      obtain ⟨N', hN'⟩ := exists_nat_ge C
      exact ⟨N', fun V => hC.mono hN'⟩)
  refine ⟨D, N, α, β, h1, h2, h3, h4, Z, hZ, fun t₁ ht₁ => ?_⟩
  obtain ⟨σ₁, hσ₁, H'⟩ := H t₁ ht₁
  refine ⟨σ₁, hσ₁, fun σ hσ0 hσ qs hqs hqZ kf M hM => ?_⟩
  obtain ⟨S, hS⟩ := H' σ hσ0 hσ qs hqs hqZ kf M hM
  exact ⟨S, fun k sh => let ⟨N', hN'⟩ := hS ⟨k, sh⟩; ⟨N', fun n => hN' n _⟩⟩

end

end Anderson3D.VarStep
