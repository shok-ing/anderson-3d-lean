import Anderson3D.MsdTileAtom
import Anderson3D.MsdLocLink

/-!
# The mean over the first trial of a tile

Moment proof, step 11, for the actual run in the box of the tile.

* `obsG_nn`: the observable of the box is not negative, at every slot and at the end of the trial, for every sample of the tile.
* **`tile_box_mean`**: its mean at the end of the trial is at most its value at the start plus `2 S` times (this value plus the number of
  sites of the box).
-/

namespace Anderson3D.Msd

open Finset
open Anderson3D.AugSweep
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPassG
open Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapAL
open AndersonTools
open scoped BigOperators Matrix

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {E : Type*} [Fintype E]
  {T : TileConfig P H s l} {st0 : GlobalStageState H.L} {m : Torus3D H.L → ℝ} {σ : Torus3D H.L → Bool} {A C_pre : ℝ}
  {B_cap : ℕ} {β ζ η lo up bm : ℝ} {B : Finset (Torus3D H.L)} {av : Torus3D H.L → ℝ} {R C K₂ : ℝ} {p : ℕ}
  {Q : CutSys (Torus3D H.L) E}

section Outcome

variable [PassFam] {k : ℕ} {hk : k < T.numSlots} {ω : TileOmega P H T}

/-- The observable before a slot is not negative. -/
lemma before_nn (hs : (slotSt T st0 σ A k ω).stopped = false) (hp : TilePrestateCondKI P H T (KP T) A C_pre (slotSt T st0 σ A k ω))
    (hT : TileSm T C_pre B_cap β ζ η lo up bm) (hB : T.K_0 ⊆ B) (ha : AvOk T av ζ (slotSt T st0 σ A k ω)) (htot : ∀ i j, 0 ≤ Q.tot i j)
    (hk : k < T.numSlots) : 0 ≤ obsT T Q B av β (slotSt T st0 σ A k ω) := by
  obtain ⟨ix, hix⟩ := exists_ix hs hk
  have h1 := (run_slotOk hs hp hT (fun x hx q hq => hB (slot_K0 x hx q hq)) ha hix (hk := hk)).con.pot_nn fun i j => sqM_nn _ _
  rw [sqM_mask] at h1
  exact wsum_nn htot h1

/-- The observable after an outcome is not negative. -/
lemma after_nn (hs : (slotSt T st0 σ A k ω).stopped = false) (hp : TilePrestateCondKI P H T (KP T) A C_pre (slotSt T st0 σ A k ω))
    (hT : TileSm T C_pre B_cap β ζ η lo up bm) (hB : T.K_0 ⊆ B) (ha : AvOk T av ζ (slotSt T st0 σ A k ω)) (htot : ∀ i j, 0 ≤ Q.tot i j)
    (idx : Fin (T.numSlots - k)) (q : Bool × Rest T st0 σ A k hk ω) (hsN : (postSt T st0 σ A k hk ω idx q).stopped = false) :
    0 ≤ obsT T Q B av β (postSt T st0 σ A k hk ω idx q) := by
  by_cases hx : pivX hs hk idx ∈ (slotSt T st0 σ A k ω).curSt.activeSet
  swap
  · obtain ⟨e1, e2⟩ := post_term hs av β idx q hsN hx
    unfold obsT
    rw [e1, e2]
    exact before_nn hs hp hT hB ha htot hk
  obtain ⟨ix, hix⟩ := exists_ix hs hk
  have hOk := run_slotOk hs hp hT (fun x hx q hq => hB (slot_K0 x hx q hq)) ha hix (hk := hk)
  have hxX : pivX hs hk idx ∈ (slotD T st0 σ A k hk ω ix).X := mem_filter.2 ⟨hx, pivX_mem hs (hk := hk) idx⟩
  have hb := fun i => post_bT hs hp hT.β0 hT.βq hT.ζ0 ha idx q hsN hx i
  have key := hOk.new_nn hxX q (fun i => (hb i).1) (fun i => (hb i).2)
  have hnew : newK (slotD T st0 σ A k hk ω ix) (slotK T st0 σ A k hk ω B ix) (pivX hs hk idx) q =
      boxK B (sqM (rawH T (postSt T st0 σ A k hk ω idx q))) := by
    ext i j
    rw [← sqM_mask]
    have hw : (slotD T st0 σ A k hk ω ix).W (pivX hs hk idx) q =
        stepZdel T (slotSt T st0 σ A k ω) (pivX hs hk idx) (ov T st0 σ A k hk ω idx q) := by
      change stepZdel T _ _ (ov T st0 σ A k hk ω (ix (pivX hs hk idx)) q) = _
      rw [hix]
    have hsl : slotK T st0 σ A k hk ω B ix (pivX hs hk idx) q = maskM B (rawH T (postSt T st0 σ A k hk ω idx q)) := by
      unfold slotK; rw [hix]
    unfold newK
    rw [hw, hsl]
    split_ifs with hl
    · have h1 := post_lost hs hp hT.sm idx q (i := i) (j := j) hl
      unfold sqM maskM
      rw [h1, ite_self, norm_zero, zero_pow two_ne_zero]
    · rfl
  rw [hnew] at key
  exact wsum_nn htot key

end Outcome

/-- **The observable is not negative.** At the end of the trial it is seen as the outcome of the last slot. -/
theorem obsG_nn (hin : TrialIn T st0 m σ A C_pre) (hT : TileSm T C_pre B_cap β ζ η lo up bm)
    (hB : T.K_0 ⊆ B) (hav : ∀ k ≤ T.numSlots, ∀ ω, goodM T st0 m σ A k ω →
      AvOk T av ζ (runTilePrefixK T (passSet T st0) st0 m σ A k ω)) (htot : ∀ i j, 0 ≤ Q.tot i j) (hN : 1 ≤ T.numSlots)
    {k : ℕ} (hk : k ≤ T.numSlots) (ω : TileOmega P H T) : 0 ≤ obsG T st0 m σ A Q B av β k ω := by
  classical
  let F := trialFam T ∅ st0 m
  have hrun : ∀ j, goodM T st0 m σ A j ω → slotSt T st0 σ A j ω = runTilePrefixK T (passSet T st0) st0 m σ A j ω :=
    fun j hg => goodM_run (R := ∅) hg
  -- the bounds before a slot
  have pre : ∀ j < T.numSlots, goodM T st0 m σ A j ω → (slotSt T st0 σ A j ω).stopped = false ∧
      TilePrestateCondKI P H T (KP T) A C_pre (slotSt T st0 σ A j ω) ∧ AvOk T av ζ (slotSt T st0 σ A j ω) := fun j hj hg => by
    have h1 := trial_link (R := ∅) hin hj hg
    exact ⟨h1.1, h1.2.1, by rw [hrun j hg]; exact hav j hj.le ω hg⟩
  unfold obsG
  split_ifs with hg
  swap
  · exact le_rfl
  rw [← hrun k hg]
  rcases hk.lt_or_eq with hlt | hkN
  · obtain ⟨hs, hp, ha⟩ := pre k hlt hg
    exact before_nn hs hp hT hB ha htot hlt
  -- the last slot
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hnk : n < T.numSlots := by omega
  have hg' : goodM T st0 m σ A n ω := ⟨runTilePrefixK_unstopped_of_le T st0 m σ A ω (Nat.le_succ n) hg.1,
    fun i hi => hg.2 i (hi.trans (Nat.le_succ n))⟩
  obtain ⟨hs, hp, ha⟩ := pre n hnk hg'
  have hov := GapAPassG.stepOverride_self T st0 σ A hnk ω
  have hsN : (slotSt T st0 σ A (n + 1) ω).stopped = false := by rw [hrun _ hg]; exact hg.1
  have h1 := after_nn (hk := hnk) hs hp hT hB ha htot (omegaLehmer T ω ⟨n, hnk⟩) (omegaAuxBit T ω ⟨n, hnk⟩, fun c => ω c.1)
  have hpost : postSt T st0 σ A n hnk ω (omegaLehmer T ω ⟨n, hnk⟩) (omegaAuxBit T ω ⟨n, hnk⟩, fun c => ω c.1) =
      slotSt T st0 σ A (n + 1) ω := congrArg (slotSt T st0 σ A (n + 1)) hov
  rw [hpost] at h1
  exact h1 hsN

/-- **The mean over the first trial of a tile, in its box.** -/
theorem tile_box_mean (fed : Finset (Torus3D H.L)) (hin : TrialIn T st0 m σ A C_pre) (hT : TileSm T C_pre B_cap β ζ η lo up bm)
    (hB : T.K_0 ⊆ B) (hav : ∀ k ≤ T.numSlots, ∀ ω, goodM T st0 m σ A k ω →
      AvOk T av ζ (runTilePrefixK T (passSet T st0) st0 m σ A k ω)) (hN : 1 ≤ T.numSlots)
    (hR : 0 < R) (hQ : Q.Ok (rhoW (dT H.L) R (p + 1)) C) (hC : 2 ^ (p + 1) ≤ C) (hρ : Cuts (rhoW (dT H.L) R (p + 1)) C)
    (hl : ∀ a b, rhoW (dT H.L) R (p + 1) a b ≤ C * Q.tot a b)
    (hnear : ∀ x, ∀ q ∈ cascadeDispBall T, ∀ q' ∈ cascadeDispBall T, rhoW (dT H.L) R (p + 1) (x + q) (x + q') ≤ C)
    (hK₂ : kerK P C_pre ≤ K₂) (hK₂1 : 1 ≤ K₂)
    (hdr : 0 ≤ driftT T C_pre B_cap η lo up bm C (lamC (up / lo) η (kerK P C_pre) bm (p + 1)) K₂) {S : ℝ}
    (hS : driftT T C_pre B_cap η lo up bm C (lamC (up / lo) η (kerK P C_pre) bm (p + 1)) K₂ * (1 + C) *
      ∑ k ∈ range T.numSlots, 1 / ((T.numSlots - k : ℕ) : ℝ) ≤ S) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    ∑ w, (@GapACond.tileP (GapACond.feedOf T fed m) P H s l T).prob w * obsG T st0 m σ A Q B av β T.numSlots w ≤
      obsT T Q B av β (initTileExecStateM T st0 m σ) + 2 * S * (obsT T Q B av β (initTileExecStateM T st0 m σ) + B.card) := by
  classical
  let F := trialFam T fed st0 m
  have htot : ∀ i j, 0 ≤ Q.tot i j := fun i j => sum_nonneg fun e _ => mul_nonneg (hQ.w0 e) (mul_nonneg (hQ.φ0 e i) (hQ.ψ0 e j))
  have hnn : ∀ k ≤ T.numSlots, ∀ ω, 0 ≤ obsG T st0 m σ A Q B av β k ω := fun k hk ω => obsG_nn hin hT hB hav htot hN hk ω
  have hp0 : ∀ w, 0 ≤ (GapACond.tileP T).prob w := (GapACond.tileP T).prob_nonneg
  have hp1 : ∑ w, (GapACond.tileP T).prob w = 1 := (GapACond.tileP T).sum_prob_eq_one
  -- after the last slot the observable is frozen
  set Y : ℕ → TileOmega P H T → ℝ := fun k => obsG T st0 m σ A Q B av β (min k T.numSlots) with hY
  have h0 : ∀ ω, Y 0 ω = obsT T Q B av β (initTileExecStateM T st0 m σ) := fun ω => by
    have hg : goodM T st0 m σ A 0 ω := (runTilePrefixG_unstopped T st0 m σ A ω 0 rfl).2
    have e : min 0 T.numSlots = 0 := Nat.zero_min _
    change obsG T st0 m σ A Q B av β (min 0 T.numSlots) ω = _
    rw [e]
    unfold obsG
    exact ite_eq_left hg
  have key := tile_mean hp0 hp1 (Y := Y) (fun k ω => hnn _ (min_le_right _ _) ω) (fun k => GapAPassG.prefixTranscript T st0 σ A k)
    (Nat.cast_nonneg B.card) (fun k hk t => ?_) hS hS0 hS1
  · have hYN : Y T.numSlots = obsG T st0 m σ A Q B av β T.numSlots := by rw [hY]; dsimp only; rw [min_self]
    rw [hYN] at key
    have h2 : ∑ ω, (GapACond.tileP T).prob ω * Y 0 ω ≤ obsT T Q B av β (initTileExecStateM T st0 m σ) := by
      calc _ ≤ ∑ ω, (GapACond.tileP T).prob ω * obsT T Q B av β (initTileExecStateM T st0 m σ) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h0 ω).le (hp0 ω)
        _ = _ := by rw [← sum_mul, hp1, one_mul]
    refine key.trans (add_le_add h2 (mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) (by positivity)))
  · have h3 := slot_atom fed hin hT hB hav hR hQ hC hρ hl hnear hK₂ hK₂1 hdr hk t
    have e1 : Y (k + 1) = obsG T st0 m σ A Q B av β (k + 1) := by rw [hY]; dsimp only; rw [min_eq_left hk]
    have e2 : Y k = obsG T st0 m σ A Q B av β k := by rw [hY]; dsimp only; rw [min_eq_left hk.le]
    rw [e1, e2]
    exact h3

end

end Anderson3D.Msd
