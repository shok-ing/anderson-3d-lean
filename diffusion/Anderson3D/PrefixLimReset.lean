import Anderson3D.PrefixLimTile
import Anderson3D.DiffuLocMark
import Anderson3D.PrefixGreenTile
import Anderson3D.DiffuLocKer

/-!
# The stored reset and the local marks converge

A family of states `st κ x` on tori of sides `L κ x` is seen in charts `f κ x` of a finite window. If the kinds are stable and the
potentials, the lengths `ℓ`, the stored fields, the clock and the energy converge, then

* `tame_boxG` : the box inverses with a convergent field converge;
* `tame_resetBoxMap` : one level of the stored reset converges at a site whose ball lies in the window;
* `tame_reset` : all levels do, in shrinking windows `V k`; `tame_reset_var` : for radii and depths which are only eventually constant;
* `tame_locMark` : the local marks `DiffuEx.locMark` converge.

The hypothesis `ResetBox` says that the operators which are inverted are box operators (`isBox_reset`): the metric condition, and a positive
lower bound of the damping along the levels. It holds along the run (`exists_loc_run`, `LocTame.im`).
The trimmed boxes are assumed to be stable in the chart (`hQ`); the stability of the sign of the stored report is a hypothesis of the last statement.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Matrix
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.PrefixTree Anderson3D.GapLoc Anderson3D.GapCRow Anderson3D.SweepReset
open AndersonTools

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

section Reset

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} [∀ κ, NeBot (l κ)] {L : ℝ → X → ℕ} [∀ κ x, NeZero (L κ x)]
  {st : ∀ κ x, GlobalStageState (L κ x)} {f : ∀ κ x, n → Torus3D (L κ x)}

/-- **What the reset reads converges**, in the chart `f`. -/
structure TameRec (l : ℝ → Filter X) (C : Set ℝ) (st : ∀ κ x, GlobalStageState (L κ x)) (f : ∀ κ x, n → Torus3D (L κ x)) : Prop where
  three : ∀ κ ∈ C, ∀ᶠ x in l κ, 3 ≤ L κ x
  inj : ∀ κ ∈ C, ∀ᶠ x in l κ, Function.Injective (f κ x)
  adj : StableOn l C fun κ x (i j : n) => decide (torusAdj (L κ x) (f κ x i) (f κ x j))
  kind : ∀ i, StableOn l C fun κ x => ((st κ x).site (f κ x i)).kind
  a : ∀ i, TameOn l C fun κ x => ((st κ x).site (f κ x i)).a
  ell : ∀ i, TameOn l C fun κ x => ((st κ x).site (f κ x i)).ℓ
  ell_pos : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, ∀ i, ((st κ x).site (f κ x i)).kind = .auxiliary → c ≤ ((st κ x).site (f κ x i)).ℓ
  t : TameOn l C fun κ x => (st κ x).t
  E : TameOn l C fun κ x => (st κ x).E

omit [∀ κ, NeBot (l κ)] [Fintype n] [DecidableEq n] in
lemma TameRec.mono {C' : Set ℝ} (h : TameRec l C st f) (hC : C' ⊆ C) : TameRec l C' st f :=
  ⟨fun κ hκ => h.three κ (hC hκ), fun κ hκ => h.inj κ (hC hκ), h.adj.mono hC, fun i => (h.kind i).mono hC, fun i => (h.a i).mono hC,
    fun i => (h.ell i).mono hC, fun κ hκ => h.ell_pos κ (hC hκ), h.t.mono hC, h.E.mono hC⟩

/-- The operators on the trimmed boxes `B κ x` with the field `r` are box operators with a common damping. -/
def ResetBox (l : ℝ → Filter X) (C : Set ℝ) (st : ∀ κ x, GlobalStageState (L κ x)) (B : ∀ κ x, Finset (Torus3D (L κ x)))
    (r : ∀ κ x, Torus3D (L κ x) → ℂ) : Prop :=
  ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, ∃ b : ℝ, 4 * (Nat.ceil (2 * b) + 2) + 2 < L κ x ∧
    (∀ y z : Torus3D (L κ x), (torusL1Dist (L κ x) y z : ℝ) / 2 - b ≤ collapsedDist (L κ x) (st κ x).terminalSet y z) ∧
    ∀ z ∈ trimBox (B κ x) (st κ x), z ∈ (st κ x).activeSet → c ≤ (st κ x).t * (r κ x z).im

/-- **Box inverses with a convergent field converge.** -/
theorem tame_boxG (h : TameRec l C st f) {B : ∀ κ x, Finset (Torus3D (L κ x))} {r : ∀ κ x, Torus3D (L κ x) → ℂ} {W : Finset n}
    (hcov : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ z ∈ B κ x, ∃ j ∈ W, f κ x j = z)
    (hQ : ∀ j, StableOn l C fun κ x => decide (f κ x j ∈ trimBox (B κ x) (st κ x)))
    (hr : ∀ j ∈ W, TameOn l C fun κ x => r κ x (f κ x j)) (hbox : ResetBox l C st B r) :
    TameOn l C fun κ x => (Matrix.submatrix (boxRes (B κ x) (st κ x).t (withR (st κ x) (r κ x)) fun _ => 1) (f κ x) (f κ x) : Matrix n n ℂ) := by
  classical
  -- the diagonal, put to zero off the box
  let y : ∀ κ x, Torus3D (L κ x) → ℂ := fun κ x z =>
    if z ∈ trimBox (B κ x) (st κ x) then (withR (st κ x) (r κ x)).physDiag z else 0
  have hyQ : ∀ κ x, ∀ z ∈ trimBox (B κ x) (st κ x), y κ x z = (withR (st κ x) (r κ x)).physDiag z := fun κ x z hz => ite_eq_left hz
  have hdiag : ∀ κ x z, (withR (st κ x) (r κ x)).physDiag z =
      if decide (((st κ x).site z).kind = .terminal) = true then (((st κ x).site z).a : ℂ)
      else (((st κ x).site z).a : ℂ) - ((st κ x).t : ℂ) * r κ x z := fun κ x z => by
    by_cases hz : ((st κ x).site z).kind = .terminal
    · rw [ite_eq_left (decide_eq_true hz)]
      exact physDiag_terminal (st := withR (st κ x) (r κ x)) fun h' => GapLoc.mem_active_iff.1 h' hz
    · rw [ite_eq_right (by simpa using hz)]
      exact physDiag_active (st := withR (st κ x) (r κ x)) (GapLoc.mem_active_iff.2 hz)
  have hy : ∀ j, TameOn l C fun κ x => y κ x (f κ x j) := fun j => by
    by_cases hj : j ∈ W
    · have h1 : TameOn l C fun κ x => (withR (st κ x) (r κ x)).physDiag (f κ x j) := by
        simp only [hdiag]
        refine TameOn.ite ((h.kind j).map fun k => decide (k = .terminal)) ?_ ?_
        · exact ((h.a j).mono fun κ hκ => hκ.1).map_continuous Complex.continuous_ofReal
        · refine ((((h.a j).prodMk h.t).prodMk (hr j hj)).mono fun κ hκ => hκ.1).map_continuous
            (g := fun p : (ℝ × ℝ) × ℂ => (p.1.1 : ℂ) - (p.1.2 : ℂ) * p.2) (by fun_prop)
      refine (TameOn.ite (hQ j) (h1.mono fun κ hκ => hκ.1) (TameOn.const (0 : ℂ))).congr fun κ _ => Eventually.of_forall fun x => ?_
      simp only [decide_eq_true_eq]; rfl
    · refine (TameOn.const (0 : ℂ)).congr fun κ hκ => ?_
      filter_upwards [hcov κ hκ, h.inj κ hκ] with x h1 h2
      refine (ite_eq_right fun h3 => hj ?_).symm
      obtain ⟨j', hj', e⟩ := h1 _ (trimBox_sub _ _ h3)
      exact h2 e ▸ hj'
  have key := tame_cutExt (f := f) (Q := fun κ x => trimBox (B κ x) (st κ x)) (y := y) (fun κ hκ => by
      filter_upwards [hcov κ hκ, h.inj κ hκ] with x h1 h2
      exact ⟨h2, fun z hz => let ⟨j, _, e⟩ := h1 z (trimBox_sub _ _ hz); ⟨j, e⟩⟩) (StableOn.pi hQ) h.adj hy h.E (fun κ hκ => by
    obtain ⟨c, hc, h1⟩ := hbox κ hκ
    refine ⟨c, hc, ?_⟩
    filter_upwards [h1] with x ⟨b, h2, h3, h4⟩ S e
    rw [cutMat_congr 0 (hyQ κ x)]
    exact isBox_reset (st κ x) (B κ x) (r κ x) h2 h3 h4 e 0)
  refine key.congr fun κ hκ => ?_
  filter_upwards [h.three κ hκ] with x hL
  rw [boxRes_withR hL, cutExt_congr (hyQ κ x)]

/-- **One level of the stored reset converges.** -/
theorem tame_resetBoxMap (h : TameRec l C st f) {B : ∀ κ x, Torus3D (L κ x) → Finset (Torus3D (L κ x))}
    {r : ∀ κ x, Torus3D (L κ x) → ℂ} {W : Finset n} {i : n} (hi : i ∈ W)
    (hcov : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ z ∈ B κ x (f κ x i), ∃ j ∈ W, f κ x j = z)
    (hQ : ∀ j, StableOn l C fun κ x => decide (f κ x j ∈ trimBox (B κ x (f κ x i)) (st κ x)))
    (hr : ∀ j ∈ W, TameOn l C fun κ x => r κ x (f κ x j)) (hbox : ResetBox l C st (fun κ x => B κ x (f κ x i)) r) :
    TameOn l C fun κ x => resetBoxMap (B κ x) (st κ x) (r κ x) (f κ x i) := by
  have hG : TameOn l C fun κ x => boxRes (B κ x (f κ x i)) (st κ x).t (withR (st κ x) (r κ x)) (fun _ => 1) (f κ x i) (f κ x i) :=
    (tame_boxG h hcov hQ hr hbox).map_continuous (g := fun M : Matrix n n ℂ => M i i) (continuous_id.matrix_elem i i)
  have h1 : ∀ κ x, resetBoxMap (B κ x) (st κ x) (r κ x) (f κ x i) =
      if decide (((st κ x).site (f κ x i)).kind = .terminal) = true then r κ x (f κ x i) else
      if decide (((st κ x).site (f κ x i)).kind = .coupled) = true then r κ x (f κ x i) + (1 / 2 : ℂ) *
        Replay.A_coupled ((st κ x).site (f κ x i)).a (st κ x).t (r κ x (f κ x i)) *
        Replay.U_coupled ((st κ x).site (f κ x i)).a (st κ x).t (r κ x (f κ x i))
          (boxRes (B κ x (f κ x i)) (st κ x).t (withR (st κ x) (r κ x)) (fun _ => 1) (f κ x i) (f κ x i))
      else r κ x (f κ x i) + (1 / 2 : ℂ) * (((st κ x).site (f κ x i)).ℓ : ℂ) *
        Replay.U_aux ((st κ x).site (f κ x i)).ℓ (r κ x (f κ x i))
          (boxRes (B κ x (f κ x i)) (st κ x).t (withR (st κ x) (r κ x)) (fun _ => 1) (f κ x i) (f κ x i)) := fun κ x => by
    rw [resetBoxMap_eq]
    cases ((st κ x).site (f κ x i)).kind <;> simp
  simp only [h1]
  refine TameOn.ite ((h.kind i).map fun k => decide (k = .terminal)) ((hr i hi).mono fun κ hκ => hκ.1) ?_
  refine TameOn.ite (((h.kind i).map fun k => decide (k = .coupled)).mono fun κ hκ => hκ.1) ?_ ?_
  · refine ((((h.a i).prodMk h.t).prodMk ((hr i hi).prodMk hG)).mono fun κ hκ => hκ.1.1).map_continuous
      (g := fun p : (ℝ × ℝ) × ℂ × ℂ => p.2.1 + (1 / 2 : ℂ) * Replay.A_coupled p.1.1 p.1.2 p.2.1 *
        Replay.U_coupled p.1.1 p.1.2 p.2.1 p.2.2) ?_
    unfold Replay.U_coupled Replay.A_coupled
    fun_prop
  · refine (((h.ell i).prodMk ((hr i hi).prodMk hG)).mono fun κ hκ => hκ.1.1).map
      (g := fun p : ℝ × ℂ × ℂ => p.2.1 + (1 / 2 : ℂ) * (p.1 : ℂ) * Replay.U_aux p.1 p.2.1 p.2.2) fun κ hκ y hy => ?_
    obtain ⟨c, hc, h2⟩ := h.ell_pos κ hκ.1.1
    have h3 : c ≤ y.1 := by
      refine ge_of_tendsto ((continuous_fst.tendsto y).comp hy) ?_
      filter_upwards [h2, hκ.1.2, hκ.2] with x h4 h5 h6
      refine h4 i ?_
      have h5' := of_decide_eq_false h5
      have h6' := of_decide_eq_false h6
      cases hk : ((st κ x).site (f κ x i)).kind <;> simp_all
    have h7 : (y.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc.trans_le h3).ne'
    unfold Replay.U_aux
    have e1 : ContinuousAt (fun p : ℝ × ℂ × ℂ => (p.1 : ℂ)) y := (Complex.continuous_ofReal.comp continuous_fst).continuousAt
    have e2 : ContinuousAt (fun p : ℝ × ℂ × ℂ => p.2.1) y := by fun_prop
    have e3 : ContinuousAt (fun p : ℝ × ℂ × ℂ => p.2.2) y := by fun_prop
    exact e2.add ((continuousAt_const.mul e1).mul ((e1.mul e3).sub (e2.div e1 h7)))

variable {R M : ℕ} {V : ℕ → Finset n}

/-- Windows for `M` levels with boxes `l1B · R`: the window `V 0` contains the balls about `V 1`, and so on. -/
structure Windows (l : ℝ → Filter X) (C : Set ℝ) (st : ∀ κ x, GlobalStageState (L κ x)) (f : ∀ κ x, n → Torus3D (L κ x)) (R M : ℕ)
    (V : ℕ → Finset n) : Prop where
  anti : ∀ k, V (k + 1) ⊆ V k
  cov : ∀ k < M, ∀ i ∈ V (k + 1), ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ z ∈ l1B (f κ x i) R, ∃ j ∈ V k, f κ x j = z
  trim : ∀ i ∈ V 1, ∀ j, StableOn l C fun κ x => decide (f κ x j ∈ trimBox (l1B (f κ x i) R) (st κ x))
  box : ∀ k < M, ∀ i ∈ V (k + 1), ResetBox l C st (fun κ x => l1B (f κ x i) R) fun κ x => DiffuEx.locR (st κ x) R k

omit [∀ κ, NeBot (l κ)] [Fintype n] [DecidableEq n] in
lemma Windows.sub (h : Windows l C st f R M V) {k : ℕ} (hk : 1 ≤ k) : V k ⊆ V 1 := by
  induction k, hk using Nat.le_induction with
  | base => exact subset_rfl
  | succ k _ ih => exact (h.anti k).trans ih

/-- **All levels of the stored reset converge.** -/
theorem tame_reset (h : TameRec l C st f) (hS : ∀ i ∈ V 0, TameOn l C fun κ x => ((st κ x).site (f κ x i)).rStored)
    (hW : Windows l C st f R M V) : ∀ k ≤ M, ∀ i ∈ V k, TameOn l C fun κ x => DiffuEx.locR (st κ x) R k (f κ x i) := by
  intro k
  induction k with
  | zero => exact fun _ i hi => hS i hi
  | succ k ih =>
    intro hk i hi
    have h1 := tame_resetBoxMap (B := fun κ x z => l1B z R) h (hW.anti k hi) (hW.cov k hk i hi)
      (hW.trim i (hW.sub (Nat.le_add_left 1 k) hi)) (ih (by omega)) (hW.box k hk i hi)
    refine h1.congr fun κ _ => Eventually.of_forall fun x => ?_
    exact (congrFun (Function.iterate_succ_apply' (resetBoxMap (fun z => l1B z R) (st κ x)) k _) (f κ x i)).symm

/-- **The stored reset with radii and depths which are eventually constant**, as in the two resets of a stage. -/
theorem tame_reset_var (h : TameRec l C st f) {ρ μ : ℝ → X → ℕ} (hρ : StableOn l C ρ) (hμ : StableOn l C μ) {i : n}
    (hW : ∀ R M : ℕ, ∃ V : ℕ → Finset n, i ∈ V M ∧
      (∀ j ∈ V 0, TameOn l {κ ∈ C | ∀ᶠ x in l κ, (ρ κ x, μ κ x) = (R, M)} fun κ x => ((st κ x).site (f κ x j)).rStored) ∧
      Windows l {κ ∈ C | ∀ᶠ x in l κ, (ρ κ x, μ κ x) = (R, M)} st f R M V) :
    TameOn l C fun κ x => storedReset (fun z => l1B z (ρ κ x)) (μ κ x) (st κ x) (f κ x i) := by
  refine TameOn.bind (hρ.prodMk hμ) (G := fun p κ x => storedReset (fun z => l1B z p.1) p.2 (st κ x) (f κ x i)) fun p => ?_
  obtain ⟨V, hi, hS, hV⟩ := hW p.1 p.2
  exact tame_reset (h.mono fun κ hκ => hκ.1) hS hV p.2 le_rfl i hi

/-- **The local marks converge.**  `W` is the window of the last field; the balls about the root lie in it. -/
theorem tame_locMark (h : TameRec l C st f) (hS : ∀ i ∈ V 0, TameOn l C fun κ x => ((st κ x).site (f κ x i)).rStored)
    (hW : Windows l C st f R (M + 1) V) {i : n} (hi : i ∈ V (M + 1))
    (hsgn : StableOn l C fun κ x => decide (((st κ x).site (f κ x i)).kind ≠ .auxiliary ∧ 0 < ((st κ x).site (f κ x i)).a)) (m : Diffu.MarkIx)
    (hm : ∀ w, m = .inr w → StableOn l C (fun κ x => decide (Diffu.Canon (L κ x) w)) ∧
      ∃ j, ∀ κ ∈ C, ∀ᶠ x in l κ, f κ x j = f κ x i + Operator.projTorus (L κ x) w) :
    TameOn l C fun κ x => DiffuEx.locMark (st κ x) R M (f κ x i) m := by
  have hr := tame_reset (M := M) h hS ⟨hW.anti, fun k hk => hW.cov k (by omega), hW.trim, fun k hk => hW.box k (by omega)⟩
  have hR := hr M le_rfl i (hW.anti M hi)
  have hact : ∀ j, StableOn l C fun κ x => decide (f κ x j ∈ (st κ x).activeSet) := fun j =>
    ((h.kind j).map fun k => decide (k ≠ .terminal)).congr fun κ _ => Eventually.of_forall fun x =>
      decide_eq_decide.2 GapLoc.mem_active_iff.symm
  have hA : TameOn l C fun κ x => DiffuEx.locA (st κ x) R M (f κ x i) := by
    have h1 : TameOn l C fun κ x => if decide (((st κ x).site (f κ x i)).kind = .coupled) = true then
        Replay.A_coupled ((st κ x).site (f κ x i)).a (st κ x).t (DiffuEx.locR (st κ x) R M (f κ x i)) else
        (((st κ x).site (f κ x i)).ℓ : ℂ) := by
      refine TameOn.ite ((h.kind i).map fun k => decide (k = .coupled)) ?_ ?_
      · refine ((((h.a i).prodMk h.t).prodMk hR).mono fun κ hκ => hκ.1).map_continuous
          (g := fun p : (ℝ × ℝ) × ℂ => Replay.A_coupled p.1.1 p.1.2 p.2) ?_
        unfold Replay.A_coupled
        fun_prop
      · exact ((h.ell i).mono fun κ hκ => hκ.1).map_continuous Complex.continuous_ofReal
    refine h1.congr fun κ _ => Eventually.of_forall fun x => ?_
    simp only [decide_eq_true_eq]; rfl
  have hite : ∀ {F : ∀ κ x, ℂ}, TameOn l C F → TameOn l C fun κ x => if f κ x i ∈ (st κ x).activeSet then F κ x else 0 := fun {F} hF =>
    (TameOn.ite (hact i) (hF.mono fun κ hκ => hκ.1) (TameOn.const (0 : ℂ))).congr fun κ _ => Eventually.of_forall fun x => by
      simp only [decide_eq_true_eq]
  rcases m with q | w
  · fin_cases q
    · exact hite (TameOn.const (1 : ℂ))
    · refine (hite (hA.map_continuous (g := fun z : ℂ => ((‖z‖ : ℝ) : ℂ)) (by fun_prop))).congr fun κ _ => Eventually.of_forall fun x => ?_
      change (if _ then _ else _) = ((if _ then _ else _ : ℝ) : ℂ)
      split_ifs <;> simp
    · refine (hite (hR.map_continuous (g := fun z : ℂ => ((z.im : ℝ) : ℂ)) (by fun_prop))).congr fun κ _ => Eventually.of_forall fun x => ?_
      change (if _ then _ else _) = ((if _ then _ else _ : ℝ) : ℂ)
      split_ifs <;> simp
    · exact hsgn.tame.map_continuous (g := fun b : Bool => ((Anderson3D.signVal b : ℝ) : ℂ)) continuous_of_discreteTopology
    · exact hite hR
  · obtain ⟨hc, j, hj⟩ := hm w rfl
    have hG := (tame_boxG h (hW.cov M (by omega) i hi) (hW.trim i (hW.sub (Nat.le_add_left 1 M) hi)) (hr M le_rfl)
      (hW.box M (by omega) i hi)).map_continuous (g := fun N : Matrix n n ℂ => N i j) (continuous_id.matrix_elem i j)
    have h1 : TameOn l C fun κ x => if (decide (Diffu.Canon (L κ x) w) && (decide (f κ x i ∈ (st κ x).activeSet) &&
        decide (f κ x j ∈ (st κ x).activeSet))) = true then
        boxRes (l1B (f κ x i) R) (st κ x).t (withR (st κ x) (DiffuEx.locR (st κ x) R M)) (fun _ => 1) (f κ x i) (f κ x j) else 0 :=
      TameOn.ite ((hc.prodMk ((hact i).prodMk (hact j))).map fun p => p.1 && (p.2.1 && p.2.2)) (hG.mono fun κ hκ => hκ.1)
        (TameOn.const (0 : ℂ))
    refine h1.congr fun κ hκ => ?_
    filter_upwards [hj κ hκ] with x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [hx]; rfl

end Reset

/-! ## Windows of `ℤ³` -/

section Win

open Anderson3D.Operator Anderson3D.GapA.Sched

/-- The cube of radius `N` about `z₀` in `ℤ³`. -/
def winB (z₀ : Site3D) (N : ℕ) : Finset Site3D := Fintype.piFinset fun a => Finset.Icc (z₀ a - N) (z₀ a + N)

lemma mem_winB {z₀ : Site3D} {N : ℕ} {v : Site3D} : v ∈ winB z₀ N ↔ dZ z₀ v ≤ N := by
  unfold winB
  rw [Fintype.mem_piFinset, dZ_le]
  refine forall_congr' fun a => ?_
  rw [Finset.mem_Icc]
  omega

/-- The chart of the cube with root `t`. -/
def winF {L N : ℕ} {z₀ : Site3D} (o : Torus3D L) (t : Site3D) (v : {v // v ∈ winB z₀ N}) : Torus3D L := coordChart o t v.1

lemma winF_inj {L N : ℕ} {z₀ : Site3D} (hL : 2 * N < L) (o : Torus3D L) (t : Site3D) :
    Function.Injective (winF (z₀ := z₀) (N := N) o t) := fun v w h => by
  refine Subtype.ext (funext fun a => ?_)
  have hv := dZ_le.1 (mem_winB.1 v.2) a
  have hw := dZ_le.1 (mem_winB.1 w.2) a
  have h1 : ((v.1 a + t a : ℤ) : ZMod L) = ((w.1 a + t a : ℤ) : ZMod L) := add_left_cancel (congrFun h a)
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  obtain ⟨k, hk⟩ := h1
  have h2 : k = 0 := by
    by_contra h0
    have h3 : (L : ℤ) ≤ |(L : ℤ) * k| := by
      rw [abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Int.one_le_abs h0)
    rw [← hk] at h3
    rcases abs_cases (w.1 a + t a - (v.1 a + t a)) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> omega
  rw [h2, mul_zero] at hk
  omega

lemma winF_l1 {L N : ℕ} [NeZero L] {z₀ : Site3D} (hL : 4 * N ≤ L) (o : Torus3D L) (t : Site3D) (v w : {v // v ∈ winB z₀ N}) :
    torusL1Dist L (winF o t v) (winF o t w) = ∑ a : Fin 3, (v.1 a - w.1 a).natAbs := by
  unfold torusL1Dist
  refine Finset.sum_congr rfl fun a _ => ?_
  have hv := dZ_le.1 (mem_winB.1 v.2) a
  have hw := dZ_le.1 (mem_winB.1 w.2) a
  have h1 := PrefixGreen.zmodDist_eq (o a) (v.1 a + t a) (w.1 a + t a) (by omega)
  rw [show v.1 a + t a - (w.1 a + t a) = v.1 a - w.1 a by ring] at h1
  exact h1

lemma winF_adj {L N : ℕ} [NeZero L] {z₀ : Site3D} (hL : 4 * N ≤ L) (o : Torus3D L) (t : Site3D) (v w : {v // v ∈ winB z₀ N}) :
    torusAdj L (winF o t v) (winF o t w) ↔ PrefixGreen.adjZ v.1 w.1 := by
  unfold torusAdj PrefixGreen.adjZ
  rw [winF_l1 hL]

lemma winF_cov {L N R r : ℕ} [NeZero L] {z₀ : Site3D} (o : Torus3D L) (t : Site3D) {v : {v // v ∈ winB z₀ N}} (hv : dZ z₀ v.1 + R ≤ r)
    (hr : r ≤ N) : ∀ z ∈ l1B (winF o t v) R, ∃ w : {v // v ∈ winB z₀ N}, dZ z₀ w.1 ≤ r ∧ winF o t w = z := fun z hz => by
  obtain ⟨w, hw, rfl⟩ := (linf_chart_iff o t v.1 R z).1 ((SweepReset.torusLinfDist_le_torusL1Dist _ z).trans (mem_l1B.1 hz))
  have h1 : dZ z₀ w ≤ r := (dZ_triangle le_rfl hw).trans hv
  exact ⟨⟨w, mem_winB.2 (h1.trans hr)⟩, h1, rfl⟩

/-- Every displacement is canonical on large tori. -/
lemma exists_canon (w : Site3D) : ∃ L₀, ∀ L ≥ L₀, Diffu.Canon L w := by
  have h := Diffu.canon_ev w (l := atTop) (L := fun n => n + 1)
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨n₀, hn⟩ := eventually_atTop.1 h
  refine ⟨n₀ + 1, fun L hL => ?_⟩
  have h1 := hn (L - 1) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at h1

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} [∀ κ, NeBot (l κ)] {L : ℝ → X → ℕ} [∀ κ x, NeZero (L κ x)]
  {st : ∀ κ x, GlobalStageState (L κ x)} {o : ∀ κ x, Torus3D (L κ x)} {t : ℝ → X → Site3D} {z₀ : Site3D} {N : ℕ}

/-- **What the reset reads in the cube of radius `N` about the position `z₀` converges**, in the chart `coordChart (o κ x) (t κ x)`.
The boxes are the balls of radius `R` which lie in the cube. -/
structure TameWin (l : ℝ → Filter X) (C : Set ℝ) (st : ∀ κ x, GlobalStageState (L κ x)) (o : ∀ κ x, Torus3D (L κ x))
    (t : ℝ → X → Site3D) (z₀ : Site3D) (N R : ℕ) : Prop where
  side : ∀ κ ∈ C, ∀ᶠ x in l κ, 4 * N + 3 ≤ L κ x
  kind : ∀ v, dZ z₀ v ≤ N → StableOn l C fun κ x => ((st κ x).site (coordChart (o κ x) (t κ x) v)).kind
  a : ∀ v, dZ z₀ v ≤ N → TameOn l C fun κ x => ((st κ x).site (coordChart (o κ x) (t κ x) v)).a
  ell : ∀ v, dZ z₀ v ≤ N → TameOn l C fun κ x => ((st κ x).site (coordChart (o κ x) (t κ x) v)).ℓ
  ell_pos : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, ∀ v, dZ z₀ v ≤ N →
    ((st κ x).site (coordChart (o κ x) (t κ x) v)).kind = .auxiliary → c ≤ ((st κ x).site (coordChart (o κ x) (t κ x) v)).ℓ
  rS : ∀ v, dZ z₀ v ≤ N → TameOn l C fun κ x => ((st κ x).site (coordChart (o κ x) (t κ x) v)).rStored
  trim : ∀ v, dZ z₀ v + R ≤ N → ∀ w, dZ z₀ w ≤ N → StableOn l C fun κ x =>
    decide (coordChart (o κ x) (t κ x) w ∈ trimBox (l1B (coordChart (o κ x) (t κ x) v) R) (st κ x))
  t : TameOn l C fun κ x => (st κ x).t
  E : TameOn l C fun κ x => (st κ x).E

omit [∀ κ, NeBot (l κ)] in
lemma TameWin.toRec {R : ℕ} (h : TameWin l C st o t z₀ N R) : TameRec l C st fun κ x => winF (z₀ := z₀) (N := N) (o κ x) (t κ x) where
  three κ hκ := (h.side κ hκ).mono fun _ _ => by omega
  inj κ hκ := (h.side κ hκ).mono fun _ _ => winF_inj (by omega) _ _
  adj := (stableOn_const fun v w : {v // v ∈ winB z₀ N} => decide (PrefixGreen.adjZ v.1 w.1)).congr fun κ hκ =>
    (h.side κ hκ).mono fun x hx => funext fun v => funext fun w => decide_eq_decide.2 (winF_adj (by omega) _ _ v w).symm
  kind v := h.kind v.1 (mem_winB.1 v.2)
  a v := h.a v.1 (mem_winB.1 v.2)
  ell v := h.ell v.1 (mem_winB.1 v.2)
  ell_pos κ hκ := let ⟨c, hc, h1⟩ := h.ell_pos κ hκ; ⟨c, hc, h1.mono fun _ h2 v => h2 v.1 (mem_winB.1 v.2)⟩
  t := h.t
  E := h.E

/-- The `ℓ¹` distance of positions. -/
def l1Z (v w : Site3D) : ℕ := ∑ a : Fin 3, (v a - w a).natAbs

lemma dZ_le_l1Z (v w : Site3D) : dZ v w ≤ l1Z v w := dZ_le.2 fun a =>
  Finset.single_le_sum (f := fun a => (v a - w a).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

lemma l1Z_triangle (v w u : Site3D) : l1Z v u ≤ l1Z v w + l1Z w u := by
  unfold l1Z
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by omega

/-- The boxes of `M` levels which the value at `v` reads are box operators: the metric condition, and a positive lower bound of the
damping at level `k` at the active sites `w` with `|v - w|₁ + k R ≤ M R`. -/
def LevelBall (l : ℝ → Filter X) (C : Set ℝ) (st : ∀ κ x, GlobalStageState (L κ x)) (o : ∀ κ x, Torus3D (L κ x))
    (t : ℝ → X → Site3D) (v : Site3D) (R M : ℕ) : Prop :=
  ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, ∃ b : ℝ, 4 * (Nat.ceil (2 * b) + 2) + 2 < L κ x ∧
    (∀ y z : Torus3D (L κ x), (torusL1Dist (L κ x) y z : ℝ) / 2 - b ≤ collapsedDist (L κ x) (st κ x).terminalSet y z) ∧
    ∀ k < M, ∀ w, l1Z v w + k * R ≤ M * R → coordChart (o κ x) (t κ x) w ∈ (st κ x).activeSet →
      c ≤ (st κ x).t * (DiffuEx.locR (st κ x) R k (coordChart (o κ x) (t κ x) w)).im

omit [∀ κ, NeBot (l κ)] in
lemma TameWin.windows {R M : ℕ} (h : TameWin l C st o t z₀ N R) {v : Site3D} (hb : LevelBall l C st o t v R M)
    (hN : dZ z₀ v + M * R ≤ N) : Windows l C st (fun κ x => winF (z₀ := z₀) (N := N) (o κ x) (t κ x)) R M
      fun k => Finset.univ.filter fun w => l1Z v w.1 + k * R ≤ M * R := by
  have hcov : ∀ k, ∀ w ∈ (Finset.univ.filter fun w : {w // w ∈ winB z₀ N} => l1Z v w.1 + (k + 1) * R ≤ M * R), ∀ κ x,
      4 * N + 3 ≤ L κ x → ∀ z ∈ l1B (winF (o κ x) (t κ x) w) R,
        ∃ u ∈ (Finset.univ.filter fun w : {w // w ∈ winB z₀ N} => l1Z v w.1 + k * R ≤ M * R), winF (o κ x) (t κ x) u = z :=
      fun k w hw κ x hx z hz => by
    have hw' := (Finset.mem_filter.1 hw).2
    have h2 : (k + 1) * R = k * R + R := by ring
    have h3 : dZ z₀ w.1 ≤ dZ z₀ v + l1Z v w.1 := dZ_triangle le_rfl (dZ_le_l1Z v w.1)
    obtain ⟨u, -, e⟩ := winF_cov (r := N) (o κ x) (t κ x) (v := w) (R := R) (by omega) le_rfl z hz
    refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, e⟩
    have h4 : l1Z w.1 u.1 ≤ R := by
      have h5 := mem_l1B.1 hz
      rwa [← e, winF_l1 (by omega)] at h5
    have h6 := l1Z_triangle v w.1 u.1
    omega
  constructor
  · intro k w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ k)) _) hw.2⟩
  · exact fun k _ w hw κ hκ => (h.side κ hκ).mono fun x hx => hcov k w hw κ x hx
  · intro w hw u
    have h1 := (Finset.mem_filter.1 hw).2
    have h3 : dZ z₀ w.1 ≤ dZ z₀ v + l1Z v w.1 := dZ_triangle le_rfl (dZ_le_l1Z v w.1)
    exact h.trim w.1 (by omega) u.1 (mem_winB.1 u.2)
  · intro k hk w hw κ hκ
    obtain ⟨c, hc, h1⟩ := hb κ hκ
    refine ⟨c, hc, ?_⟩
    filter_upwards [h1, h.side κ hκ] with x ⟨b, h2, h3, h4⟩ hx
    refine ⟨b, h2, h3, fun z hz hza => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hcov k w hw κ x hx z (trimBox_sub _ _ hz)
    exact h4 k hk u.1 (Finset.mem_filter.1 hu).2 hza

lemma l1Z_self (v : Site3D) : l1Z v v = 0 := by simp [l1Z]

/-- **The stored reset converges** at every position whose ball of radius `M R` lies in the cube. -/
theorem TameWin.reset {R M : ℕ} (h : TameWin l C st o t z₀ N R) {v : Site3D} (hb : LevelBall l C st o t v R M)
    (hv : dZ z₀ v + M * R ≤ N) :
    TameOn l C fun κ x => storedReset (fun z => l1B z R) M (st κ x) (coordChart (o κ x) (t κ x) v) :=
  tame_reset (M := M) h.toRec (fun w _ => h.rS w.1 (mem_winB.1 w.2)) (h.windows hb hv) M le_rfl
    ⟨v, mem_winB.2 (by omega)⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [l1Z_self, Nat.zero_add]⟩)

/-- **Radii and depths which are eventually constant.**  On the set of factors with radius `R` and depth `M` a cube of radius
`N ≥ |v - z₀| + M R` must converge. -/
theorem tame_reset_win {ρ μ : ℝ → X → ℕ} (hρ : StableOn l C ρ) (hμ : StableOn l C μ) {v : Site3D}
    (h : ∀ R M : ℕ, ∃ (z₀ : Site3D) (N : ℕ), dZ z₀ v + M * R ≤ N ∧
      TameWin l {κ ∈ C | ∀ᶠ x in l κ, (ρ κ x, μ κ x) = (R, M)} st o t z₀ N R ∧
      LevelBall l {κ ∈ C | ∀ᶠ x in l κ, (ρ κ x, μ κ x) = (R, M)} st o t v R M) :
    TameOn l C fun κ x => storedReset (fun z => l1B z (ρ κ x)) (μ κ x) (st κ x) (coordChart (o κ x) (t κ x) v) := by
  refine TameOn.bind (hρ.prodMk hμ) (G := fun p κ x => storedReset (fun z => l1B z p.1) p.2 (st κ x)
    (coordChart (o κ x) (t κ x) v)) fun p => ?_
  obtain ⟨z₀, N, h1, h2, h3⟩ := h p.1 p.2
  exact h2.reset h3 h1

/-- **The local marks converge** at every position which is far enough from the boundary of the cube.  One more level is needed, for the
row of the Green matrix with the last field. -/
theorem TameWin.locMark {R M : ℕ} (h : TameWin l C st o t z₀ N R) (hL : ∀ κ ∈ C, Tendsto (L κ) (l κ) atTop) {v : Site3D}
    (hb : LevelBall l C st o t v R (M + 1))
    (hsgn : StableOn l C fun κ x => decide (((st κ x).site (coordChart (o κ x) (t κ x) v)).kind ≠ .auxiliary ∧
      0 < ((st κ x).site (coordChart (o κ x) (t κ x) v)).a)) (m : Diffu.MarkIx)
    (hv : dZ z₀ v + (M + 1) * R ≤ N) (hm : ∀ w, m = .inr w → dZ z₀ v + dZ 0 w ≤ N) :
    TameOn l C fun κ x => DiffuEx.locMark (st κ x) R M (coordChart (o κ x) (t κ x) v) m := by
  refine tame_locMark (M := M) h.toRec (fun w _ => h.rS w.1 (mem_winB.1 w.2)) (h.windows hb hv)
    (i := ⟨v, mem_winB.2 (by omega)⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [l1Z_self, Nat.zero_add]⟩) hsgn m
    fun w hw => ⟨?_, ?_⟩
  · obtain ⟨L₀, hL₀⟩ := exists_canon w
    refine (stableOn_const true).congr fun κ hκ => ((hL κ hκ).eventually_ge_atTop L₀).mono fun x hx => ?_
    exact (decide_eq_true (hL₀ _ hx)).symm
  · have hvw : dZ z₀ (v + w) ≤ N := by
      refine le_trans (dZ_le.2 fun a => ?_) (hm w hw)
      have h1 := dZ_le.1 (le_refl (dZ z₀ v)) a
      have h2 := dZ_le.1 (le_refl (dZ 0 w)) a
      simp only [Pi.zero_apply, Pi.add_apply] at h2 ⊢
      omega
    refine ⟨⟨v + w, mem_winB.2 hvw⟩, fun κ _ => Eventually.of_forall fun x => funext fun a => ?_⟩
    change o κ x a + (((v a + w a) + t κ x a : ℤ) : ZMod (L κ x)) = o κ x a + ((v a + t κ x a : ℤ) : ZMod (L κ x)) + ((w a : ℤ) : ZMod (L κ x))
    push_cast; ring

end Win

end

end Anderson3D.PrefixLim
