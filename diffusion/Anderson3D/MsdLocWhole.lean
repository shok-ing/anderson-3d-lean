import Anderson3D.MsdLocSrc
import Anderson3D.GapASchedConfig

/-!
# The sweep of a stage in the full space

Moment proof, steps 10 to 12 and the sweep of step 14.

* `SweepIn`: what is known about the sweep of a stage at one energy: the law of each tile given the past, the tails of the committed
  trials, the events "alive", the moduli, the conditions on the constants.
* `WtIn`: the weight, its cuts, and the size `S` of the drift of a tile.
* `SweepIn.con`: contraction at every position.
* **`sweep_obs`**: the mean of the weighted potential over the sweep: factor `1 + 2 κ`, `κ = 4096 · 2 S (2 + C₁)`, plus `2 κ L³`.
-/

namespace Anderson3D.Msd

open Finset Filter
open Anderson3D.AugSweep
open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.Multiscale Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapLoc Anderson3D.GapAL Anderson3D.GapAUniform
open Anderson3D.GapALegal
open AndersonTools
open scoped BigOperators Matrix Topology

noncomputable section

set_option linter.unusedSectionVars false

section Def

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}

/-- **The sweep of a stage at one energy.** `A j` are the samples alive before the tile at position `j`. -/
structure SweepIn (C : ℝ) (F : SeedFam P_priv I pSite) (A_pass C_pre : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
    (acc : ℕ → FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT)
    (d : FullOmega H.L H.m PrivCoord PrivVal → ∀ k, TileDecision (sched F A_pass signOf s) k)
    (st : FullOmega H.L H.m PrivCoord PrivVal → GlobalStageState H.L)
    (atom : ∀ j, j < (sched F A_pass signOf s).order.length → FullOmega H.L H.m PrivCoord PrivVal → Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (fed : ∀ j, j < (sched F A_pass signOf s).order.length → FullOmega H.L H.m PrivCoord PrivVal → Finset (Torus3D H.L))
    (A : ℕ → Finset (FullOmega H.L H.m PrivCoord PrivVal)) (av : FullOmega H.L H.m PrivCoord PrivVal → Torus3D H.L → ℝ)
    (B_cap : ℕ) (β ζ η lo up bm : ℝ) : Prop where
  link : ∀ j hj, TileLink F A_pass C_pre signOf s j hj (acc j) d (atom j hj) (fed j hj)
  acc_eq : ∀ j ω, acc j ω = prefixAccM (sched F A_pass signOf s) ω (d ω) (st ω) j
  com : ∀ ω, CommittedAll (TrialTails C) (sched F A_pass signOf s) ω (d ω) (st ω)
  anti : ∀ j, A (j + 1) ⊆ A j
  atomA : ∀ j hj, ∀ ω ∈ A j, ∀ ω' ∈ atom j hj ω, ω' ∈ A j
  ok : ∀ j hj, ∀ ω ∈ A (j + 1), ω ∉ badAt F A_pass signOf s j hj (acc j)
  avA : ∀ j hj, ∀ ω ∈ A j, ∀ ω' ∈ atom j hj ω, av ω' = av ω
  sm : ∀ i, TileSm ((sched F A_pass signOf s).cfg i) C_pre B_cap β ζ η lo up bm
  avOk : ∀ j (hj : j < (sched F A_pass signOf s).order.length), ∀ ω ∈ A j, let T := (sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]
    ∀ k ≤ T.numSlots, ∀ w, goodM T (acc j ω).st (acc j ω).mass (signOf (acc j ω).st) A_pass k w →
      AvOk T (av ω) ζ (runTilePrefixK T (passSet T (acc j ω).st) (acc j ω).st (acc j ω).mass (signOf (acc j ω).st) A_pass k w)
  ζ1 : ζ ≤ 1
  η0 : H.clock s ^ (1 / 2 : ℝ) ≤ η
  num : (1 + ζ) ^ 2 * (1 - β) * (1 + xiC C (H.clock s)) ≤ 1 - η
  tst : H.clock s ≤ schedTstar I.B

/-- **The weight in a stage.** `S` bounds the drift of a tile, `κ` the drift of a colour. -/
structure WtIn (F : SeedFam P_priv I pSite) (A_pass C_pre : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
    (B_cap : ℕ) (η lo up bm : ℝ) {E : Type} [Fintype E] (Q : CutSys (Torus3D H.L) E) (R C₁ K₂ S W : ℝ) (p : ℕ) : Prop where
  R0 : 0 < R
  Qok : Q.Ok (rhoW (dT H.L) R (p + 1)) C₁
  pC : 2 ^ (p + 1) ≤ C₁
  cuts : Cuts (rhoW (dT H.L) R (p + 1)) C₁
  low : ∀ a b, rhoW (dT H.L) R (p + 1) a b ≤ C₁ * Q.tot a b
  near : ∀ i, let T := (sched F A_pass signOf s).cfg i
    ∀ x, ∀ q ∈ cascadeDispBall T, ∀ q' ∈ cascadeDispBall T, rhoW (dT H.L) R (p + 1) (x + q) (x + q') ≤ C₁
  K2 : kerK P C_pre ≤ K₂
  K21 : 1 ≤ K₂
  dr0 : ∀ i, 0 ≤ driftT ((sched F A_pass signOf s).cfg i) C_pre B_cap η lo up bm C₁ (lamC (up / lo) η (kerK P C_pre) bm (p + 1)) K₂
  dr : ∀ i, driftT ((sched F A_pass signOf s).cfg i) C_pre B_cap η lo up bm C₁ (lamC (up / lo) η (kerK P C_pre) bm (p + 1)) K₂ * (1 + C₁) *
        ∑ k ∈ range ((sched F A_pass signOf s).cfg i).numSlots, 1 / ((((sched F A_pass signOf s).cfg i).numSlots - k : ℕ) : ℝ) ≤ S
  S0 : 0 ≤ S
  S1 : S ≤ 1
  totW : ∀ a b, Q.tot a b ≤ W
  rhoWW : ∀ a b, rhoW (dT H.L) R (p + 1) a b ≤ W

/-- The mean of the weighted potential over the samples of `A`. -/
def meanP {E : Type} [Fintype E] (Q : CutSys (Torus3D H.L) E) (A : Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (M : FullOmega H.L H.m PrivCoord PrivVal → Matrix (Torus3D H.L) (Torus3D H.L) ℝ) (b : FullOmega H.L H.m PrivCoord PrivVal → Torus3D H.L → ℝ)
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) : ℝ :=
  ∑ ω ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob ω * wsum Q.tot (pot (M ω) (b ω))

end Def

section Con

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  {C : ℝ} {F : SeedFam P_priv I pSite} {A_pass C_pre : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m}
  {acc : ℕ → FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT} {d st atom fed}
  {A : ℕ → Finset (FullOmega H.L H.m PrivCoord PrivVal)} {av : FullOmega H.L H.m PrivCoord PrivVal → Torus3D H.L → ℝ}
  {B_cap : ℕ} {β ζ η lo up bm : ℝ} (hI : SweepIn C F A_pass C_pre signOf s acc d st atom fed A av B_cap β ζ η lo up bm)

include hI

lemma SweepIn.slots (i : Fin (sched F A_pass signOf s).nT) : 1 ≤ ((sched F A_pass signOf s).cfg i).numSlots :=
  (sched_consts F A_pass signOf s i).2.2.2.2.2.1

/-- The committed trial of a tile which leaves the sample alive is its first trial. -/
lemma SweepIn.trial (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length) (ω : FullOmega H.L H.m PrivCoord PrivVal) (hω : ω ∈ A (j + 1)) :
    let T := (sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]
    let r := fun n => runTileFreeM T (acc j ω).st (acc j ω).mass (signOf (acc j ω).st) A_pass n
      ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)
    CommTrial (sched F A_pass signOf s) (acc j ω) (acc (j + 1) ω) T (acc j ω).st (signOf (acc j ω).st)
        ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω) r ∧ TrialTails C T r ∧
      (∀ x ∈ (acc j ω).st.activeSet, (acc j ω).mass x ≠ 0) ∧ AvOk T (av ω) ζ (r 0) ∧ AvOk T (av ω) ζ (r T.numSlots) := by
  intro T r
  have hb := hI.ok j hj ω hω
  have hac := (hI.link j hj).accept ω hb
  have hgd := (hI.link j hj).good ω hb
  have hstep := prefixAccM_succ (sched F A_pass signOf s) ω (d ω) (st ω) j hj
  rw [tileStepM_accept _ ω _ _ _ hac, ← hI.acc_eq, ← hI.acc_eq] at hstep
  have hq := (hI.com ω).first j hj hac
  rw [← hI.acc_eq] at hq
  have hfr : ∀ k ≤ T.numSlots, runTilePrefixK T (passSet T (acc j ω).st) (acc j ω).st (acc j ω).mass (signOf (acc j ω).st) A_pass k
      ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω) = r k := fun k hk =>
    runTilePrefixK_eq_free _ _ _ _ _ _ (hgd k hk).1
  have hav := fun k hk => hI.avOk j hj ω (hI.anti j hω) k hk _ (hgd k hk)
  refine ⟨⟨rfl, fun x => ⟨((acc j ω).st.site x).pending, rfl⟩, rfl, ?_, ?_, ?_⟩, hq, ?_, ?_, ?_⟩
  · rw [hstep]; rfl
  · rw [hstep]; rfl
  · rw [hstep]
  · exact start_mass ((hI.link j hj).input ω) (hI.slots _) ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)
  · have := hav 0 (Nat.zero_le _); rw [hfr 0 (Nat.zero_le _)] at this; exact this
  · have := hav _ le_rfl; rw [hfr _ le_rfl] at this; exact this

/-- **Contraction at every position.** -/
theorem SweepIn.con (hC : 1 ≤ C) (hη : 0 < η) (hlen : 0 < (sched F A_pass signOf s).order.length) (j : ℕ)
    (hj : j ≤ (sched F A_pass signOf s).order.length) (ω : FullOmega H.L H.m PrivCoord PrivVal) (hω : ω ∈ A j) :
    (∃ v, Con (accK (H.clock s) (acc j ω).st (acc j ω).mass * Matrix.diagonal (accB (av ω) β (acc j ω).st (acc j ω).mass)) v η) ∧
      ∀ i, 0 ≤ accB (av ω) β (acc j ω).st (acc j ω).mass i := by
  rcases hj.lt_or_eq with hlt | rfl
  · have hin := (hI.link j hlt).input ω
    have hN := hI.slots (sched F A_pass signOf s).order[j]
    set w := (sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω with hw
    have h1 := first_eq (sch := sched F A_pass signOf s) (acc := acc j ω) ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
      (signOf (acc j ω).st) w (start_mass hin hN w) (start_pre hin hN w).hHG (av ω) β
    have h2 := start_con hin (hI.sm _) hN w (hI.avOk j hlt ω hω 0 (Nat.zero_le _) w (goodM_zero w))
    rw [h1.1, h1.2]
    exact ⟨⟨_, h2.1⟩, h2.2⟩
  · obtain ⟨n, hn⟩ : ∃ n, (sched F A_pass signOf s).order.length = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hlen).symm⟩
    have hn' : n < (sched F A_pass signOf s).order.length := by omega
    have hω' : ω ∈ A (n + 1) := hn ▸ hω
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI.trial n hn' ω hω'
    obtain ⟨e3, e4⟩ := end_eq h1 (h2.caps _ le_rfl).inv (av ω) β
    have hs := hI.sm (sched F A_pass signOf s).order[n]
    rw [hn, e3, e4]
    exact ⟨⟨_, caps_con hC (h2.caps _ le_rfl) hs.β0 hs.βq hs.ζ0 h5 hη hI.num⟩,
      fun i => (caps_b (h2.caps _ le_rfl) hs.β0 hs.βq hs.ζ0 h5 i).1⟩

end Con

end

end Anderson3D.Msd
