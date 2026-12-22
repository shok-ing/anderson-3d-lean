import Anderson3D.AugSweepTiles
import Anderson3D.AugSweepOne
import Anderson3D.AugSweepLink
import Anderson3D.AugSweepFreed

/-!
# The augmented sweep, part 27: the exceptional event of a tile

Section 5.4 of the diffusion paper.

* `rhoSh sh`, `ust_geo`: the sites of an index of `Ust sh` are at mutual distance at most `rhoSh sh`, in every volume.
* `runDet_pred`, `link_average`: a bound of the tile law for every sample is a bound in the full space.

* `recEv`: the event `BadRec` of a first trial, as a function of the state before the tile.
* **`link_good`**: off `badAt` and off `recEv` the record of the tile, restricted to `B`, is at most `t^(a*/2) / 8`.
* **`link_rec_prob`**: `recEv` has probability at most `exp(-t^(-κ/10))` below a clock threshold.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.Multiscale Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapLoc Anderson3D.GapAL Anderson3D.GapAUniform
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

set_option linter.unusedSectionVars false

/-! ## The shapes -/

/-- A bound of the distance of the two sites of a shape. -/
def rhoSh {k : ℕ} (sh : Fin k → Diffu.Shape) : ℕ := ∑ o, ∑ i, ((sh o).1 i).natAbs

lemma zmodDist_cast_le {L : ℕ} [NeZero L] (x : ZMod L) (n : ℤ) : ResetGeom.zmodDist x (x + (n : ZMod L)) ≤ n.natAbs := by
  have hc : ∀ m : ℕ, ((m : ZMod L)).val ≤ m := fun m => by rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  unfold ResetGeom.zmodDist
  rcases Int.natAbs_eq n with h | h
  · refine (min_le_right _ _).trans ?_
    have e : x + (n : ZMod L) - x = (n.natAbs : ZMod L) := by rw [add_sub_cancel_left]; nth_rewrite 1 [h]; exact Int.cast_natCast _
    rw [e]; exact hc _
  · refine (min_le_left _ _).trans ?_
    have e : x - (x + (n : ZMod L)) = (n.natAbs : ZMod L) := by
      rw [sub_add_cancel_left]; nth_rewrite 1 [h]; rw [Int.cast_neg, neg_neg]; exact Int.cast_natCast _
    rw [e]; exact hc _

lemma dist_shape_le {L : ℕ} [NeZero L] {k : ℕ} (sh : Fin k → Diffu.Shape) (z : Torus3D L) (o : Fin k) :
    ResetGeom.torusL1Dist L z (z + projTorus L (sh o).1) ≤ rhoSh sh := by
  have h1 : ResetGeom.torusL1Dist L z (z + projTorus L (sh o).1) ≤ ∑ i, ((sh o).1 i).natAbs :=
    Finset.sum_le_sum fun i _ => zmodDist_cast_le (z i) ((sh o).1 i)
  exact h1.trans (Finset.single_le_sum (f := fun o => ∑ i, ((sh o).1 i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o))

theorem ust_geo {L : ℕ} [NeZero L] {k : ℕ} (sh : Fin k → Diffu.Shape) : UGeo (Ust (L := L) sh) (rhoSh sh) := by
  have hself : ∀ z : Torus3D L, ResetGeom.torusL1Dist L z z = 0 := fun z => by
    have := ResetGeom.torusL1Dist_self L z; exact this
  have hone : ∀ x z : Torus3D L, Uo sh (Sum.inl x) z ≠ 0 → z = x := fun x z h => by
    by_contra hne
    refine h ?_
    simp only [Uo, ap]
    exact ite_eq_right fun e => hne e.symm
  have key : ∀ i : Torus3D L ⊕ Mix L k, (∃ z, Uo sh i z ≠ 0) ∧
      ∀ z z', Uo sh i z ≠ 0 → Uo sh i z' ≠ 0 → (ResetGeom.torusL1Dist L z z' : ℝ) ≤ rhoSh sh := by
    rintro (x | m)
    · refine ⟨⟨x, ?_⟩, fun z z' h h' => ?_⟩
      · simp only [Uo, ap]
        simp
      · rw [hone x z h, hone x z' h', hself]; exact_mod_cast Nat.zero_le _
    · refine ⟨⟨m.1, (uo_ne sh m _).2 (Or.inl rfl)⟩, fun z z' h h' => ?_⟩
      have h0 : (0 : ℝ) ≤ rhoSh sh := Nat.cast_nonneg _
      rcases (uo_ne sh m z).1 h with rfl | rfl <;> rcases (uo_ne sh m z').1 h' with rfl | rfl
      · rw [hself]; exact_mod_cast Nat.zero_le _
      · exact_mod_cast dist_shape_le sh m.1 m.2
      · rw [ResetGeom.torusL1Dist_comm]; exact_mod_cast dist_shape_le sh m.1 m.2
      · rw [hself]; exact_mod_cast Nat.zero_le _
  exact ⟨fun i => (key (under i)).1, fun i => (key (under i)).2⟩

/-! ## From the tile law to the full space -/

open Classical in
/-- Every event that is a predicate of the sequence of states is `RunDet`. -/
theorem runDet_pred {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (K : Finset (Torus3D H.L)) (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (σ : Torus3D H.L → Bool) (A : ℝ)
    (p : (ℕ → TileExecState P H T) → Prop) :
    GapACond.RunDet T K st0 m σ A
      (Finset.univ.filter fun ω : TileOmega P H T => p fun k => runTilePrefixK T K st0 m σ A k ω) := by
  intro ω₁ ω₂ h
  rw [Finset.mem_filter, Finset.mem_filter, funext h]
  simp only [Finset.mem_univ, true_and]

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}

open Classical in
/-- **A bound of the tile law for every sample is a bound in the full space.** -/
theorem link_average {F : SeedFam P_priv I pSite} {A_pass C_pre : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
    {s : Fin H.m} {j : ℕ} {hj : j < (sched F A_pass signOf s).order.length} {acc d atom fed}
    (L : TileLink F A_pass C_pre signOf s j hj acc d atom fed) {b : ℝ}
    (ev : SweepAccM H.L (sched F A_pass signOf s).nT →
      Finset (TileOmega P H ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])))
    (hdet : ∀ ω, GapACond.RunDet ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
      (passSet ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st) (acc ω).st (acc ω).mass
      (signOf (acc ω).st) A_pass (ev (acc ω)))
    (hb : ∀ ω, (@GapACond.tileP (GapACond.feedOf ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
        (fed ω) (acc ω).mass) P H _ _ ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])).eventProb
        (ev (acc ω)) ≤ b) (ω₀ : FullOmega H.L H.m PrivCoord PrivVal) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
      (evAt F A_pass signOf s j hj acc ev) ≤ b := by
  set Q := fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv with hQ
  set E := evAt F A_pass signOf s j hj acc ev with hE
  set 𝒜 := Finset.univ.image atom with h𝒜
  have hmem : ∀ C ∈ 𝒜, ∀ ω ∈ C, atom ω = C := by
    intro C hC ω hω
    obtain ⟨ω', -, rfl⟩ := Finset.mem_image.1 hC
    exact (L.part ω' ω hω).1
  have hsplit : ∀ X : Finset (FullOmega H.L H.m PrivCoord PrivVal), Q.eventProb X = ∑ C ∈ 𝒜, Q.eventProb (C ∩ X) := by
    intro X
    unfold Replay.FiniteProductSpace.eventProb
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr (Finset.ext fun ω => ?_) fun _ _ => rfl
      constructor
      · intro h
        exact Finset.mem_biUnion.2 ⟨atom ω, Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.mem_inter.2 ⟨L.self ω, h⟩⟩
      · intro h
        obtain ⟨_, _, h⟩ := Finset.mem_biUnion.1 h
        exact (Finset.mem_inter.1 h).2
    · intro C hC D hD hne
      refine Finset.disjoint_left.2 fun ω h1 h2 => hne ?_
      rw [← hmem C hC ω (Finset.mem_inter.1 h1).1, ← hmem D hD ω (Finset.mem_inter.1 h2).1]
  have h1 : Q.eventProb Finset.univ = 1 := eventProb_univ' Q ω₀
  calc Q.eventProb E = ∑ C ∈ 𝒜, Q.eventProb (C ∩ E) := hsplit E
    _ ≤ ∑ C ∈ 𝒜, b * Q.eventProb (C ∩ Finset.univ) := by
        refine Finset.sum_le_sum fun C hC => ?_
        obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 hC
        rw [Finset.inter_univ, L.law ω ev (hdet ω)]
        exact mul_le_mul_of_nonneg_right (hb ω) (Replay.FiniteProductSpace.eventProb_nonneg _ _)
    _ = b := by rw [← Finset.mul_sum, ← hsplit, h1, mul_one]

/-! ## The event of the record -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The event `BadRec` of the first trial at position `j`. -/
def recEv (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
    (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length) (κ : ℂ →+* ℂ) (U : Matrix ι (Torus3D H.L) ℂ)
    (bit : Torus3D H.L → ι) (B : Finset ι) (acc : SweepAccM H.L (sched F A_pass signOf s).nT) :
    Finset (TileOmega P H ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])) :=
  Finset.univ.filter fun ω => BadRec κ U bit B fun k =>
    runTilePrefixK ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
      (passSet ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) acc.st) acc.st acc.mass
      (signOf acc.st) A_pass k ω

variable {F : SeedFam P_priv I pSite} {A_pass C_pre : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
  {s : Fin H.m} {j : ℕ} {hj : j < (sched F A_pass signOf s).order.length} {κ : ℂ →+* ℂ}
  {U : Matrix ι (Torus3D H.L) ℂ} {bit : Torus3D H.L → ι} {B : Finset ι}

/-- **Off the two events the record of the tile is small.** -/
theorem link_good {st : FullOmega H.L H.m PrivCoord PrivVal → GlobalStageState H.L} {acc d atom fed}
    (L : TileLink F A_pass C_pre signOf s j hj acc d atom fed) {ω : FullOmega H.L H.m PrivCoord PrivVal}
    (hacc : acc ω = prefixAccM (sched F A_pass signOf s) ω (d ω) (st ω) j)
    (h1 : ω ∉ badAt F A_pass signOf s j hj acc)
    (h2 : ω ∉ evAt F A_pass signOf s j hj acc (recEv F A_pass signOf s j hj κ U bit B)) :
    OpNormLe (boxM B (recTile κ U bit (sched F A_pass signOf s) ω (d ω) (st ω) j))
      (1 / 8 * H.clock s ^ (Freedman.aStarPar / 2)) := by
  have ha := L.accept ω h1
  have hg := L.good ω h1
  have h3 : ¬ BadRec κ U bit B fun k => runTilePrefixK ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
      (passSet ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st) (acc ω).st (acc ω).mass
      (signOf (acc ω).st) A_pass k ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω) := fun h => by
    classical
    exact h2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
  unfold BadRec at h3
  push Not at h3
  have h4 := h3 _ le_rfl (hg _ le_rfl)
  have e : recTile κ U bit (sched F A_pass signOf s) ω (d ω) (st ω) j =
      recSum κ U bit (fun k => runTilePrefixK ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
        (passSet ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st) (acc ω).st (acc ω).mass
        (signOf (acc ω).st) A_pass k ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω))
        ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]).numSlots := by
    unfold recTile
    rw [dite_eq_left hj, ite_eq_left ha, ← hacc]
    unfold recSum
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_range.1 hn
    dsimp only
    rw [runTilePrefixK_eq_free _ _ _ _ _ _ (hg n hn'.le).1, runTilePrefixK_eq_free _ _ _ _ _ _ (hg (n + 1) hn').1]
    rfl
  rw [e]; exact h4

/-- **The probability of the event of the record.** The clock threshold depends on the constants only. -/
theorem link_rec_prob {C_D c : ℝ} (B₀ : ℕ) (hCD : 1 ≤ C_D) (hc1 : 1 ≤ c) :
    ∃ t_star : ℝ, 0 < t_star ∧ ∀ {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
      [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
      {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
      {F : SeedFam P_priv I pSite} {A_pass C_pre : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m}
      {j : ℕ} {hj : j < (sched F A_pass signOf s).order.length} {acc d atom fed}
      (_ : TileLink F A_pass C_pre signOf s j hj acc d atom fed), I.B = B₀ → H.clock s ≤ t_star →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {κ : ℂ →+* ℂ}, ((∀ z, κ z = z) ∨ ∀ z, κ z = star z) →
      ∀ {U : Matrix ι (Torus3D H.L) ℂ} {b : ℝ}, Stack U b → ∀ {bit : Torus3D H.L → ι} {n₀ : ℕ},
      (∀ x, U (bit x) x ≠ 0) → (∀ i, (Finset.univ.filter fun z => U i z ≠ 0).card ≤ n₀) →
      (∀ z, (Finset.univ.filter fun i => U i z ≠ 0).card ≤ n₀) → tileC P C_pre b I.B n₀ ≤ c →
      ∀ B : Finset ι, (B.card : ℝ) ≤ C_D * H.clock s ^ (-40 : ℝ) → ∀ _ω₀ : FullOmega H.L H.m PrivCoord PrivVal,
      (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (evAt F A_pass signOf s j hj acc (recEv F A_pass signOf s j hj κ U bit B)) ≤
          Real.exp (-(H.clock s ^ (-(Freedman.kPar / 10)))) := by
  obtain ⟨t_star, h0, h⟩ := trial_freedman (one_le_schedC B₀) hCD hc1
  refine ⟨t_star, h0, ?_⟩
  intro P H PrivCoord _ _ PrivVal _ _ P_priv I pSite F A_pass C_pre signOf s j hj acc d atom fed L hB ht ι _ _ κ hκ U b hU
    bit n₀ hbit hrow hcol hc B hBc ω₀
  subst hB
  refine link_average L _ (fun ω => runDet_pred _ _ _ _ _ _ _) (fun ω => ?_) ω₀
  exact h _ _ _ _ _ _ _ (L.input ω) L.small rfl ht hκ hU hbit hrow hcol hc B hBc

/-- The exponential is below every power of the clock. -/
lemma exists_exp_pow (p : ℝ) {k : ℝ} (hk : 0 < k) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → Real.exp (-(t ^ (-k))) ≤ C * t ^ p := by
  obtain ⟨n, hn⟩ := exists_nat_ge (p / k)
  refine ⟨n.factorial, by exact_mod_cast Nat.factorial_pos n, fun t ht0 ht1 => ?_⟩
  have hy : 0 < t ^ (-k) := by positivity
  have h1 := Real.pow_div_factorial_le_exp (t ^ (-k)) hy.le n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h2 : (t ^ (-k)) ^ n = t ^ (-(k * n)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; ring
  have h3 : t ^ (-p) ≤ t ^ (-(k * n)) := by
    refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (neg_le_neg ?_)
    rw [div_le_iff₀ hk] at hn; linarith
  rw [h2, div_le_iff₀ hf] at h1
  have h4 : t ^ p * t ^ (-p) = 1 := by rw [← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero]
  have h5 : 0 < t ^ p := by positivity
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), ← h4]
  calc _ ≤ t ^ p * (Real.exp (t ^ (-k)) * n.factorial) := mul_le_mul_of_nonneg_left (h3.trans h1) h5.le
    _ = _ := by ring

end

end Anderson3D.AugSweep
