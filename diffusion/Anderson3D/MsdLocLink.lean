import Anderson3D.AugSweepBad

/-!
# Means over the trial of a tile in the full space

Moment proof, step 11. `TileLink.law` gives the law of the first trial of a tile given the past, for events. Here is the same
for means of real functions of the path of the trial.

* `pathOf`: the states of the trial of the tile at position `j`, from the state before the tile and the coordinates.
* `link_atom`: on one atom the mean is the mean under the tile law. **`link_mean_on`**: the bound below on a union of atoms.
* **`tile_full`**: one tile in the full space, from the bound of the box under the tile law and the comparison of the torus with the box.
* **`link_mean`**: a bound of the mean under the tile law, for every state before the tile, is a bound in the full space.
-/

namespace Anderson3D.Msd

open scoped BigOperators
open Anderson3D.AugSweep
open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.Multiscale Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapLoc Anderson3D.GapAL Anderson3D.GapAUniform
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

set_option linter.unusedSectionVars false

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}

/-- The states of the first trial of the tile at position `j`. -/
def pathOf (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m) (j : ℕ)
    (hj : j < (sched F A_pass signOf s).order.length) (acc : SweepAccM H.L (sched F A_pass signOf s).nT)
    (w : TileOmega P H ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])) :
    ℕ → TileExecState P H ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) := fun k =>
  runTilePrefixK ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
    (passSet ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) acc.st) acc.st acc.mass (signOf acc.st) A_pass k w

open Classical in
/-- **The mean over one atom** of a function `X` of the path is the mean under the tile law times the probability of the atom. -/
theorem link_atom {F : SeedFam P_priv I pSite} {A_pass C_pre : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
    {s : Fin H.m} {j : ℕ} {hj : j < (sched F A_pass signOf s).order.length} {acc d atom fed}
    (L : TileLink F A_pass C_pre signOf s j hj acc d atom fed) (ω₀ : FullOmega H.L H.m PrivCoord PrivVal)
    (X : (ℕ → TileExecState P H ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])) → ℝ) :
    ∑ ω ∈ atom ω₀, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob ω *
        X (pathOf F A_pass signOf s j hj (acc ω) ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)) =
      (∑ w, (@GapACond.tileP (GapACond.feedOf ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
        (fed ω₀) (acc ω₀).mass) P H _ _ ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])).prob w *
        X (pathOf F A_pass signOf s j hj (acc ω₀) w)) *
      (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (atom ω₀) := by
  classical
  set Q := fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv with hQ
  set a := acc ω₀ with ha
  have hacc : ∀ ω ∈ atom ω₀, acc ω = a := fun ω hω => (L.part ω₀ ω hω).2
  set sd := fun ω => (sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω with hsd
  set Q' := @GapACond.tileP (GapACond.feedOf ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
        (fed ω₀) a.mass) P H _ _ ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) with hQ'
  let g : TileOmega P H ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) → ℝ := fun w =>
    X (pathOf F A_pass signOf s j hj a w)
  -- the law of the level sets
  have hlaw : ∀ y : ℝ, ∑ ω ∈ (atom ω₀).filter (fun ω => g (sd ω) = y), Q.prob ω =
      (∑ w ∈ Finset.univ.filter (fun w => g w = y), Q'.prob w) * Q.eventProb (atom ω₀) := fun y => by
    have h1 := L.law ω₀ (fun a' => Finset.univ.filter fun w => X (pathOf F A_pass signOf s j hj a' w) = y)
      (runDet_pred _ _ _ _ _ _ fun r => X r = y)
    unfold Replay.FiniteProductSpace.eventProb at h1 ⊢
    rw [← h1]
    refine Finset.sum_congr (Finset.ext fun ω => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, Finset.mem_inter]
    refine and_congr_right fun hω => ?_
    unfold evAt
    rw [Finset.mem_filter, Finset.mem_filter, hacc ω hω]
    simp only [Finset.mem_univ, true_and]
    rfl
  have h2 : ∑ ω ∈ atom ω₀, Q.prob ω * X (pathOf F A_pass signOf s j hj (acc ω) (sd ω)) =
      ∑ ω ∈ atom ω₀, Q.prob ω * g (sd ω) := Finset.sum_congr rfl fun ω hω => by rw [hacc ω hω]
  -- all values of `g`
  set vals := Finset.univ.image g with hvals
  have h4 : ∑ ω ∈ atom ω₀, Q.prob ω * g (sd ω) = ∑ y ∈ vals, y * ∑ ω ∈ (atom ω₀).filter (fun ω => g (sd ω) = y), Q.prob ω := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := atom ω₀) (t := vals) (g := fun ω => g (sd ω))
      fun ω _ => Finset.mem_image_of_mem g (Finset.mem_univ (sd ω))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [(Finset.mem_filter.1 hω).2, mul_comm]
  have h5 : ∑ w, Q'.prob w * g w = ∑ y ∈ vals, y * ∑ w ∈ Finset.univ.filter (fun w => g w = y), Q'.prob w := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := vals) (g := g)
      fun w _ => Finset.mem_image_of_mem g (Finset.mem_univ w)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [(Finset.mem_filter.1 hω).2, mul_comm]
  change ∑ ω ∈ atom ω₀, Q.prob ω * X (pathOf F A_pass signOf s j hj (acc ω) (sd ω)) = (∑ w, Q'.prob w * g w) * Q.eventProb (atom ω₀)
  rw [h2, h4, h5, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by rw [hlaw y, mul_assoc]

/-- **A bound of the mean under the tile law is a bound in the full space**, on an event `A` which is a union of atoms. The function
`X ω` of the path of the trial and the bound `b ω` are constant on the atoms. -/
theorem link_mean_on {F : SeedFam P_priv I pSite} {A_pass C_pre : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
    {s : Fin H.m} {j : ℕ} {hj : j < (sched F A_pass signOf s).order.length} {acc d atom fed}
    (L : TileLink F A_pass C_pre signOf s j hj acc d atom fed) (A : Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (hA : ∀ ω ∈ A, ∀ ω' ∈ atom ω, ω' ∈ A)
    (X : FullOmega H.L H.m PrivCoord PrivVal →
      (ℕ → TileExecState P H ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])) → ℝ)
    (b : FullOmega H.L H.m PrivCoord PrivVal → ℝ) (hX : ∀ ω ∈ A, ∀ ω' ∈ atom ω, X ω' = X ω ∧ b ω' = b ω)
    (hb : ∀ ω ∈ A, ∑ w, (@GapACond.tileP (GapACond.feedOf ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
        (fed ω) (acc ω).mass) P H _ _ ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])).prob w *
        X ω (pathOf F A_pass signOf s j hj (acc ω) w) ≤ b ω) :
    ∑ ω ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob ω *
        X ω (pathOf F A_pass signOf s j hj (acc ω) ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)) ≤
      ∑ ω ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob ω * b ω := by
  classical
  set 𝒜 := A.image atom with h𝒜
  have hmem : ∀ C ∈ 𝒜, ∀ ω ∈ C, atom ω = C := by
    intro C hC ω hω
    obtain ⟨ω', -, rfl⟩ := Finset.mem_image.1 hC
    exact (L.part ω' ω hω).1
  have hsplit : ∀ f : FullOmega H.L H.m PrivCoord PrivVal → ℝ, ∑ ω ∈ A, f ω = ∑ C ∈ 𝒜, ∑ ω ∈ C, f ω := by
    intro f
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr (Finset.ext fun ω => ?_) fun _ _ => rfl
      constructor
      · intro h
        exact Finset.mem_biUnion.2 ⟨atom ω, Finset.mem_image_of_mem _ h, L.self ω⟩
      · intro h
        obtain ⟨C, hC, h⟩ := Finset.mem_biUnion.1 h
        obtain ⟨ω', h', rfl⟩ := Finset.mem_image.1 hC
        exact hA ω' h' ω h
    · intro C hC D hD hne
      refine Finset.disjoint_left.2 fun ω h1 h2 => hne ?_
      rw [← hmem C hC ω h1, ← hmem D hD ω h2]
  rw [hsplit, hsplit]
  refine Finset.sum_le_sum fun C hC => ?_
  obtain ⟨ω₀, h0, rfl⟩ := Finset.mem_image.1 hC
  have h2 := link_atom L ω₀ (X ω₀)
  have h3 : ∑ ω ∈ atom ω₀, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob ω * b ω =
      b ω₀ * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (atom ω₀) := by
    unfold Replay.FiniteProductSpace.eventProb
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω hω => by rw [(hX ω₀ h0 ω hω).2, mul_comm]
  have h4 : ∑ ω ∈ atom ω₀, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob ω *
        X ω (pathOf F A_pass signOf s j hj (acc ω) ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)) =
      ∑ ω ∈ atom ω₀, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob ω *
        X ω₀ (pathOf F A_pass signOf s j hj (acc ω) ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)) :=
    Finset.sum_congr rfl fun ω hω => by rw [(hX ω₀ h0 ω hω).1]
  rw [h4, h2, h3]
  exact mul_le_mul_of_nonneg_right (hb ω₀ h0) (Replay.FiniteProductSpace.eventProb_nonneg _ _)

/-- The same on the whole space. -/
theorem link_mean {F : SeedFam P_priv I pSite} {A_pass C_pre : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
    {s : Fin H.m} {j : ℕ} {hj : j < (sched F A_pass signOf s).order.length} {acc d atom fed}
    (L : TileLink F A_pass C_pre signOf s j hj acc d atom fed)
    (X : SweepAccM H.L (sched F A_pass signOf s).nT →
      (ℕ → TileExecState P H ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])) → ℝ)
    (b : SweepAccM H.L (sched F A_pass signOf s).nT → ℝ)
    (hb : ∀ ω, ∑ w, (@GapACond.tileP (GapACond.feedOf ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
        (fed ω) (acc ω).mass) P H _ _ ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])).prob w *
        X (acc ω) (pathOf F A_pass signOf s j hj (acc ω) w) ≤ b (acc ω)) :
    ∑ ω, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob ω *
        X (acc ω) (pathOf F A_pass signOf s j hj (acc ω) ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)) ≤
      ∑ ω, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob ω * b (acc ω) :=
  link_mean_on L Finset.univ (fun _ _ _ _ => Finset.mem_univ _) (fun ω => X (acc ω)) (fun ω => b (acc ω))
    (fun ω _ ω' h => by rw [(L.part ω ω' h).2]; exact ⟨rfl, rfl⟩) fun ω _ => hb ω

open Classical in
/-- **One tile in the full space.** `A` is the event "alive before the tile", `A'` "alive after it". `f`, `f'` are the observables on the torus
before and after the tile, `r` the observable of the box before the tile, `Y ω` the one of the box as a function of the path. -/
theorem tile_full {F : SeedFam P_priv I pSite} {A_pass C_pre : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
    {s : Fin H.m} {j : ℕ} {hj : j < (sched F A_pass signOf s).order.length} {acc d atom fed}
    (L : TileLink F A_pass C_pre signOf s j hj acc d atom fed) {A A' : Finset (FullOmega H.L H.m PrivCoord PrivVal)} (hA' : A' ⊆ A)
    (hA : ∀ ω ∈ A, ∀ ω' ∈ atom ω, ω' ∈ A)
    {Y : FullOmega H.L H.m PrivCoord PrivVal →
      (ℕ → TileExecState P H ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])) → ℝ}
    {f f' r D : FullOmega H.L H.m PrivCoord PrivVal → ℝ} {S err : ℝ} (hY0 : ∀ ω ∈ A, ∀ w, 0 ≤ Y ω (pathOf F A_pass signOf s j hj (acc ω) w))
    (hX : ∀ ω ∈ A, ∀ ω' ∈ atom ω, Y ω' = Y ω ∧ r ω' = r ω ∧ D ω' = D ω)
    (hb : ∀ ω ∈ A, ∑ w, (@GapACond.tileP (GapACond.feedOf ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
        (fed ω) (acc ω).mass) P H _ _ ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])).prob w *
        Y ω (pathOf F A_pass signOf s j hj (acc ω) w) ≤ r ω + 2 * S * (r ω + D ω))
    (hstay : ∀ ω ∈ A', f' ω ≤ f ω +
      (Y ω (pathOf F A_pass signOf s j hj (acc ω) ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)) - r ω) + err)
    (hlost : ∀ ω ∈ A, 0 ≤ f ω + (0 - r ω) + err) :
    ∑ ω ∈ A', (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob ω * f' ω ≤
      ∑ ω ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob ω * (f ω + 2 * S * (r ω + D ω) + err) := by
  set q := (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob with hq
  have hq0 : ∀ ω, 0 ≤ q ω := fun ω => Replay.FiniteProductSpace.prob_nonneg _ ω
  have h1 := link_mean_on L A hA Y (fun ω => r ω + 2 * S * (r ω + D ω))
    (fun ω hω ω' hω' => ⟨(hX ω hω ω' hω').1, by rw [(hX ω hω ω' hω').2.1, (hX ω hω ω' hω').2.2]⟩) hb
  set y : FullOmega H.L H.m PrivCoord PrivVal → ℝ := fun ω =>
    Y ω (pathOf F A_pass signOf s j hj (acc ω) ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)) with hy
  have h2 : ∑ ω ∈ A', q ω * f' ω ≤ ∑ ω ∈ A, q ω * (f ω + (y ω - r ω) + err) := by
    rw [← Finset.sum_sdiff hA']
    have h3 : 0 ≤ ∑ ω ∈ A \ A', q ω * (f ω + (y ω - r ω) + err) := Finset.sum_nonneg fun ω hω => by
      have hωA := (Finset.mem_sdiff.1 hω).1
      refine mul_nonneg (hq0 ω) ?_
      have := hlost ω hωA
      have := hY0 ω hωA ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)
      change 0 ≤ y ω at this
      linarith
    have h4 : ∑ ω ∈ A', q ω * f' ω ≤ ∑ ω ∈ A', q ω * (f ω + (y ω - r ω) + err) :=
      Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hstay ω hω) (hq0 ω)
    linarith
  refine h2.trans ?_
  have h5 : ∑ ω ∈ A, q ω * (f ω + (y ω - r ω) + err) = ∑ ω ∈ A, q ω * y ω + ∑ ω ∈ A, q ω * (f ω - r ω + err) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ => by ring
  have h6 : ∑ ω ∈ A, q ω * (f ω + 2 * S * (r ω + D ω) + err) =
      ∑ ω ∈ A, q ω * (r ω + 2 * S * (r ω + D ω)) + ∑ ω ∈ A, q ω * (f ω - r ω + err) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ => by ring
  rw [h5, h6]
  exact add_le_add h1 le_rfl

end

end Anderson3D.Msd
