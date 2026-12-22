import Anderson3D.MsdLocAcc
import Anderson3D.MsdLocMean

/-!
# One tile of the sweep in the full space

Moment proof, steps 11 and 12. The weighted potential on the torus, on the samples which are alive, changes in one tile by at
most `2 S` times the source of the box of the tile, up to a small error.

* `start_pre`, `start_mass`, `start_con`: what the inputs of the first trial say about the state before the tile, for every sample.
* **`tile_obs`**: the hypothesis `htile` of `colour_step`.
-/

namespace Anderson3D.Msd

open Finset Filter
open Anderson3D.AugSweep
open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.Multiscale Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapLoc Anderson3D.GapAL Anderson3D.GapAUniform
open AndersonTools
open scoped BigOperators Matrix Topology

noncomputable section

set_option linter.unusedSectionVars false

section Start

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {A C_pre : ℝ} {σ : Torus3D H.L → Bool}
  {st0 : GlobalStageState H.L} {m : Torus3D H.L → ℝ}

lemma goodM_zero (ω : TileOmega P H T) : goodM T st0 m σ A 0 ω := (runTilePrefixG_unstopped T st0 m σ A ω 0 rfl).2

/-- The prestate condition at the start of the first trial. -/
lemma start_pre (hin : TrialIn T st0 m σ A C_pre) (hN : 1 ≤ T.numSlots) (ω : TileOmega P H T) :
    TilePrestateCondKS P H T (passSet T st0) A C_pre (initTileExecStateM T st0 m σ) := (hin.pre 0 hN ω (goodM_zero ω)).1

lemma start_mass (hin : TrialIn T st0 m σ A C_pre) (hN : 1 ≤ T.numSlots) (ω : TileOmega P H T) : ∀ x ∈ st0.activeSet, m x ≠ 0 := by
  intro x hx h0
  have hact : (initTileExecStateM T st0 m σ).curSt.activeSet = st0.activeSet := preconvertStateM_activeSet _ _ _ _
  have h1 := ((start_pre hin hN ω).hpm_act x (hact ▸ hx)).1
  rw [initM_portMass, ite_eq_left hx, h0] at h1
  linarith [P.hq0]

/-- **The contraction at the start of the first trial**, on the torus. -/
lemma start_con {B_cap : ℕ} {β ζ η lo up bm : ℝ} (hin : TrialIn T st0 m σ A C_pre) (hT : TileSm T C_pre B_cap β ζ η lo up bm)
    (hN : 1 ≤ T.numSlots) (ω : TileOmega P H T) {av : Torus3D H.L → ℝ} (ha : AvOk T av ζ (initTileExecStateM T st0 m σ)) :
    Con (kerE T (initTileExecStateM T st0 m σ) * Matrix.diagonal (bT T av β (initTileExecStateM T st0 m σ)))
        (vT T (initTileExecStateM T st0 m σ)) η ∧
      ∀ i, 0 ≤ bT T av β (initTileExecStateM T st0 m σ) i := by
  classical
  let F := trialFam T ∅ st0 m
  have hg := goodM_zero (T := T) (st0 := st0) (m := m) (σ := σ) (A := A) ω
  obtain ⟨hs, hp, hrun⟩ := trial_link (R := ∅) hin hN hg
  have e : slotSt T st0 σ A 0 ω = initTileExecStateM T st0 m σ := hrun
  have ha' : AvOk T av ζ (slotSt T st0 σ A 0 ω) := by rw [e]; exact ha
  obtain ⟨ix, hix⟩ := exists_ix hs hN
  have h1 := (run_slotOk (B := univ) hs hp hT (fun _ _ _ _ => mem_univ _) ha' hix (hk := hN)).con
  have h2 := fun i => (bT_bd hp hT.β0 hT.βq hT.ζ0 ha' i).1
  rw [sqM_mask] at h1
  have e2 : boxK univ (sqM (rawH T (slotSt T st0 σ A 0 ω))) = sqM (rawH T (slotSt T st0 σ A 0 ω)) := by
    ext i j; unfold boxK; simp
  rw [e2, e] at h1
  rw [e] at h2
  exact ⟨h1, h2⟩

variable {Ω : Type} {sch : SweepSchedule P H Ω s} {acc : SweepAccM H.L sch.nT}

/-- The state before the tile is the start of its first trial. -/
theorem first_eq (T : TileConfig P H s l) (σ : Torus3D H.L → Bool) (ω : TileOmega P H T) (hm : ∀ x ∈ acc.st.activeSet, acc.mass x ≠ 0)
    (hinv : tilePhysOp T (initTileExecStateM T acc.st acc.mass σ) * (initTileExecStateM T acc.st acc.mass σ).fullG = 1)
    (av : Torus3D H.L → ℝ) (β : ℝ) :
    accK (H.clock s) acc.st acc.mass = kerE T (initTileExecStateM T acc.st acc.mass σ) ∧
      accB av β acc.st acc.mass = bT T av β (initTileExecStateM T acc.st acc.mass σ) := by
  set r := fun n => runTileFreeM T acc.st acc.mass σ sch.A_pass n ω with hr
  have h : CommTrial sch acc { acc with st := { acc.st with site := (r T.numSlots).curSt.site }, mass := (r T.numSlots).portMass } T
      acc.st σ ω r := ⟨hr, fun x => ⟨(acc.st.site x).pending, rfl⟩, rfl, rfl, rfl, rfl⟩
  exact start_eq h hm hinv av β

end Start

/-! ## The tile in the full space -/

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}

open Classical in
/-- **One tile of the sweep.** `A` is the event "alive before the tile", `A'` "alive after it", `av ω` the moduli used in the sweep. The
threshold for the clock depends on `C` only. -/
theorem tile_obs {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
      {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
      {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
      {F : SeedFam P_priv I pSite} {A_pass C_pre : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m} {j : ℕ}
      {hj : j < (sched F A_pass signOf s).order.length} {acc d atom fed} (_ : TileLink F A_pass C_pre signOf s j hj acc d atom fed)
      {st : FullOmega H.L H.m PrivCoord PrivVal → GlobalStageState H.L} {acc' : FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT}
      (_ : ∀ ω, acc ω = prefixAccM (sched F A_pass signOf s) ω (d ω) (st ω) j)
      (_ : ∀ ω, acc' ω = prefixAccM (sched F A_pass signOf s) ω (d ω) (st ω) (j + 1))
      (_ : ∀ ω, CommittedAll (TrialTails C) (sched F A_pass signOf s) ω (d ω) (st ω))
      {A A' : Finset (FullOmega H.L H.m PrivCoord PrivVal)} (_ : A' ⊆ A) (_ : ∀ ω ∈ A, ∀ ω' ∈ atom ω, ω' ∈ A)
      (_ : ∀ ω ∈ A', ω ∉ badAt F A_pass signOf s j hj acc)
      {av : FullOmega H.L H.m PrivCoord PrivVal → Torus3D H.L → ℝ} (_ : ∀ ω ∈ A, ∀ ω' ∈ atom ω, av ω' = av ω)
      {β ζ η lo up bm : ℝ} {B_cap : ℕ} (T : TileConfig P H s.val _)
      (_ : T = (sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (_ : TileSm T C_pre B_cap β ζ η lo up bm)
      (_ : ∀ ω ∈ A, ∀ k ≤ T.numSlots, ∀ w, goodM T (acc ω).st (acc ω).mass (signOf (acc ω).st) A_pass k w →
        AvOk T (av ω) ζ (runTilePrefixK T (passSet T (acc ω).st) (acc ω).st (acc ω).mass (signOf (acc ω).st) A_pass k w))
      (_ : 1 ≤ T.numSlots) (_ : T.K_0 ⊆ T.Q_test) (_ : ζ ≤ 1) (_ : H.clock s = t) (_ : t ^ (1 / 2 : ℝ) ≤ η)
      (_ : (1 + ζ) ^ 2 * (1 - β) * (1 + xiC C t) ≤ 1 - η)
      {E : Type} [Fintype E] {Q : CutSys (Torus3D H.L) E} {R C₁ K₂ S W : ℝ} {p : ℕ}
      (_ : 0 < R) (_ : Q.Ok (rhoW (dT H.L) R (p + 1)) C₁) (_ : 2 ^ (p + 1) ≤ C₁) (_ : Cuts (rhoW (dT H.L) R (p + 1)) C₁)
      (_ : ∀ a b, rhoW (dT H.L) R (p + 1) a b ≤ C₁ * Q.tot a b)
      (_ : ∀ x, ∀ q ∈ cascadeDispBall T, ∀ q' ∈ cascadeDispBall T, rhoW (dT H.L) R (p + 1) (x + q) (x + q') ≤ C₁)
      (_ : kerK P C_pre ≤ K₂) (_ : 1 ≤ K₂)
      (_ : 0 ≤ driftT T C_pre B_cap η lo up bm C₁ (lamC (up / lo) η (kerK P C_pre) bm (p + 1)) K₂)
      (_ : driftT T C_pre B_cap η lo up bm C₁ (lamC (up / lo) η (kerK P C_pre) bm (p + 1)) K₂ * (1 + C₁) *
        ∑ k ∈ range T.numSlots, 1 / ((T.numSlots - k : ℕ) : ℝ) ≤ S) (_ : 0 ≤ S) (_ : S ≤ 1) (_ : ∀ a b, Q.tot a b ≤ W),
      ∑ ω ∈ A', (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob ω *
          wsum Q.tot (pot (accK (H.clock s) (acc' ω).st (acc' ω).mass) (accB (av ω) β (acc' ω).st (acc' ω).mass)) ≤
        ∑ ω ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob ω *
          (wsum Q.tot (pot (accK (H.clock s) (acc ω).st (acc ω).mass) (accB (av ω) β (acc ω).st (acc ω).mass)) +
            2 * S * (wsum Q.tot (pot (boxK T.Q_test (accK (H.clock s) (acc ω).st (acc ω).mass)) (accB (av ω) β (acc ω).st (acc ω).mass)) +
              T.Q_test.card) + Fintype.card (Torus3D H.L) * (W * (2 * Real.exp (-(1 / t))))) := by
  filter_upwards [tile_point hC, self_mem_nhdsWithin] with t hpt ht0
  intro P H PrivCoord _ _ PrivVal _ _ P_priv I pSite F A_pass C_pre signOf s j hj acc d atom fed L st acc' hacc hacc' hcom A A' hA' hA hbad
    av hav β ζ η lo up bm B_cap T hTe hT hok hN hK0 hζ1 ht hη hnum E _ Q R C₁ K₂ S W p hR hQ hC₁ hρ hl hnear hK₂ hK₂1 hdr hS hS0 hS1 hW
  subst hTe
  set T := (sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j] with hT'
  have hTt : T.t = t := ht
  have htot : ∀ a b, 0 ≤ Q.tot a b := fun i j => sum_nonneg fun e _ => mul_nonneg (hQ.w0 e) (mul_nonneg (hQ.φ0 e i) (hQ.ψ0 e j))
  have herr : 0 ≤ Fintype.card (Torus3D H.L) * (W * (2 * Real.exp (-(1 / t)))) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ((htot 0 0).trans (hW 0 0)) (by positivity))
  -- the state before the tile
  have hin := L.input
  have hm := fun ω => start_mass (hin ω) hN ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)
  have hfe := fun ω => first_eq (sch := sched F A_pass signOf s) (acc := acc ω) T (signOf (acc ω).st)
    ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω) (hm ω)
    (start_pre (hin ω) hN ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)).hHG (av ω) β
  have hr : ∀ ω, wsum Q.tot (pot (boxK T.Q_test (accK (H.clock s) (acc ω).st (acc ω).mass)) (accB (av ω) β (acc ω).st (acc ω).mass)) =
      obsT T Q T.Q_test (av ω) β (initTileExecStateM T (acc ω).st (acc ω).mass (signOf (acc ω).st)) := fun ω => by
    rw [(hfe ω).1, (hfe ω).2]; rfl
  have hok0 : ∀ ω ∈ A, AvOk T (av ω) ζ (initTileExecStateM T (acc ω).st (acc ω).mass (signOf (acc ω).st)) := fun ω hω =>
    hok ω hω 0 (Nat.zero_le _) ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω) (goodM_zero _)
  refine tile_full L hA' hA (Y := fun ω path => if prefixGood T path T.numSlots then obsT T Q T.Q_test (av ω) β (path T.numSlots) else 0)
    (D := fun _ => (T.Q_test.card : ℝ)) ?_ ?_ ?_ ?_ ?_
  · intro ω hω w
    exact obsG_nn (hin ω) hT hK0 (hok ω hω) htot hN le_rfl w
  · intro ω hω ω' hω'
    have e1 := (L.part ω ω' hω').2
    have e2 := hav ω hω ω' hω'
    refine ⟨?_, ?_, rfl⟩
    · funext path; rw [e2]
    · rw [e1, e2]
  · intro ω hω
    have h1 := tile_box_mean (fed ω) (hin ω) hT hK0 (hok ω hω) hN hR hQ hC₁ hρ hl hnear hK₂ hK₂1 hdr hS hS0 hS1
    rw [← hr ω] at h1
    exact h1
  · intro ω hω
    have hb := hbad ω hω
    have hac := L.accept ω hb
    have hgd := L.good ω hb
    have hstep := prefixAccM_succ (sched F A_pass signOf s) ω (d ω) (st ω) j hj
    rw [tileStepM_accept _ ω _ _ _ hac, ← hacc, ← hacc'] at hstep
    have hq := (hcom ω).first j hj hac
    rw [← hacc] at hq
    have hct : CommTrial (sched F A_pass signOf s) (acc ω) (acc' ω) T (acc ω).st (signOf (acc ω).st)
        ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)
        (fun n => runTileFreeM T (acc ω).st (acc ω).mass (signOf (acc ω).st) A_pass n
          ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)) := by
      refine ⟨rfl, fun x => ⟨((acc ω).st.site x).pending, rfl⟩, rfl, ?_, ?_, ?_⟩ <;> rw [hstep] <;> rfl
    have hfr : ∀ k ≤ T.numSlots, runTilePrefixK T (passSet T (acc ω).st) (acc ω).st (acc ω).mass (signOf (acc ω).st) A_pass k
        ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω) =
        runTileFreeM T (acc ω).st (acc ω).mass (signOf (acc ω).st) A_pass k
          ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω) := fun k hk =>
      runTilePrefixK_eq_free _ _ _ _ _ _ (hgd k hk).1
    have hk := hpt hTt hct hq (hm ω) (av ω) β ζ η hT.β0 hT.βq hT.ζ0 hζ1 (hok0 ω (hA' hω))
      (by have := hok ω (hA' hω) _ le_rfl _ (hgd _ le_rfl); rw [hfr _ le_rfl] at this; exact this) hη (by linarith [hT.η1]) hnum Q.tot W htot hW
    refine hk.trans (le_of_eq ?_)
    have hg : prefixGood T (pathOf F A_pass signOf s j hj (acc ω) ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω))
        T.numSlots := hgd _ le_rfl
    rw [ite_eq_left hg]
    have e : pathOf F A_pass signOf s j hj (acc ω) ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω) T.numSlots =
        runTileFreeM T (acc ω).st (acc ω).mass (signOf (acc ω).st) A_pass T.numSlots
          ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω) := hfr _ le_rfl
    rw [e]; rfl
  · intro ω hω
    obtain ⟨c1, c2⟩ := start_con (hin ω) hT hN ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω) (hok0 ω hω)
    rw [(hfe ω).1, (hfe ω).2]
    exact killed_le htot c1 (kerE_nn _) c2 _ herr

end

end Anderson3D.Msd
