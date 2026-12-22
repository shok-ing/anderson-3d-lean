import Anderson3D.MsdTileRun
import Anderson3D.AugSweepLink

/-!
# The drift of a slot on the atoms of the transcript

Moment proof, step 11: the hypothesis of `tile_mean`, for the actual run.

* `atom_le`: a bound of the sum over the remaining slots, at every unstopped prefix, is a bound on every atom of the transcript.
* `obsG`: the observable of the first trial, zero from the first bad prefix on.
* **`slot_atom`**: the drift of `obsG` in one slot, on every atom.
-/

namespace Anderson3D.Msd

open Finset
open Anderson3D.AugSweep
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPassG
open Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapAL
open AndersonTools
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

section Atom

variable [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
  (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)

/-- **From the sum over the remaining slots to the atoms.** -/
theorem atom_le {k : ℕ} (hk : k < T.numSlots) {f G : TileOmega P H T → ℝ}
    (hf : ∀ ω, (slotSt T st0 initSign A_pass k ω).stopped = true → f ω = 0)
    (hG : ∀ ω, (slotSt T st0 initSign A_pass k ω).stopped = true → 0 ≤ G ω)
    (hG' : ∀ ω₁ ω₂, (∀ j ≤ k, slotSt T st0 initSign A_pass j ω₁ = slotSt T st0 initSign A_pass j ω₂) → G ω₁ = G ω₂)
    (h : ∀ ω, (slotSt T st0 initSign A_pass k ω).stopped = false →
      ∑ idx : Fin (T.numSlots - k), ∑ q, outW T st0 initSign A_pass k hk ω q * f (ov T st0 initSign A_pass k hk ω idx q) ≤
        ((T.numSlots - k : ℕ) : ℝ) * G ω)
    (t : Fin (k + 1) → (c : TileCoord H.L T.numSlots T.U_phys (H.m - s)) →
      Option (TileVal H.L T.numSlots T.U_phys (H.m - s) c)) :
    ∑ ω ∈ univ.filter (fun ω => GapAPassG.prefixTranscript T st0 initSign A_pass k ω = t), (GapACond.tileP T).prob ω * f ω ≤
      ∑ ω ∈ univ.filter (fun ω => GapAPassG.prefixTranscript T st0 initSign A_pass k ω = t), (GapACond.tileP T).prob ω * G ω := by
  classical
  by_cases ht : ∃ ω₀, GapAPassG.prefixTranscript T st0 initSign A_pass k ω₀ = t
  swap
  · rw [filter_eq_empty_iff.2 fun ω _ hω => ht ⟨ω, hω⟩, sum_empty, sum_empty]
  obtain ⟨ω₀, rfl⟩ := ht
  set F := univ.filter fun ω => GapAPassG.prefixTranscript T st0 initSign A_pass k ω =
    GapAPassG.prefixTranscript T st0 initSign A_pass k ω₀ with hF
  have hst : ∀ ω ∈ F, ∀ j ≤ k, slotSt T st0 initSign A_pass j ω = slotSt T st0 initSign A_pass j ω₀ := fun ω hω j hj =>
    (runG_eq_of_transcript T st0 initSign A_pass (mem_filter.1 hω).2 j hj).symm
  have hp : ∀ ω, 0 ≤ (GapACond.tileP T).prob ω := (GapACond.tileP T).prob_nonneg
  cases hs : (slotSt T st0 initSign A_pass k ω₀).stopped
  swap
  · refine sum_le_sum fun ω hω => ?_
    have h1 : (slotSt T st0 initSign A_pass k ω).stopped = true := by rw [hst ω hω k le_rfl]; exact hs
    rw [hf ω h1, mul_zero]
    exact mul_nonneg (hp ω) (hG ω h1)
  have hGs : ∑ ω ∈ F, (GapACond.tileP T).prob ω * G ω = (∑ ω ∈ F, (GapACond.tileP T).prob ω) * G ω₀ := by
    rw [sum_mul]; exact sum_congr rfl fun ω hω => by rw [hG' ω ω₀ (hst ω hω)]
  rw [hGs]
  have hZ0 : 0 ≤ ∑ ω ∈ F, (GapACond.tileP T).prob ω := sum_nonneg fun ω _ => hp ω
  rcases hZ0.eq_or_lt with hZ | hZ
  · rw [← hZ, zero_mul]
    refine (sum_eq_zero fun ω hω => ?_).le
    rw [(sum_eq_zero_iff_of_nonneg fun ω _ => hp ω).1 hZ.symm ω hω, zero_mul]
  have hfib := GapAPassG.prefixTranscript_fiber_eq_cylinder T st0 initSign A_pass k ω₀
  have hc := (GapAPassG.step_condExp_avg_over_rem T st0 initSign A_pass k hk f hf ω₀).2 hs (by
    rw [← hfib]; exact hZ)
  have hn : (0 : ℝ) < ((T.numSlots - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  have he : OrdinaryTile.finCondExp (GapACond.tileP T) (GapAPassG.prefixTranscript T st0 initSign A_pass k) f ω₀ =
      (∑ ω ∈ F, (GapACond.tileP T).prob ω)⁻¹ * ∑ ω ∈ F, (GapACond.tileP T).prob ω * f ω := by
    unfold OrdinaryTile.finCondExp
    dsimp only
    refine (ite_eq_right ?_).trans rfl
    exact hZ.ne'
  rw [he, sum_outW T st0 initSign A_pass hk ω₀ fun idx ξ u => f (ov T st0 initSign A_pass k hk ω₀ idx (ξ, u))] at hc
  have h1 := h ω₀ hs
  simp only [smul_eq_mul] at hc
  have h2 : (∑ ω ∈ F, (GapACond.tileP T).prob ω)⁻¹ * ∑ ω ∈ F, (GapACond.tileP T).prob ω * f ω ≤ G ω₀ := by
    rw [hc, inv_mul_le_iff₀ hn]
    exact h1
  rwa [inv_mul_le_iff₀ hZ] at h2

end Atom

section Slot

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {E : Type*} [Fintype E]

open Classical in
/-- The observable of the first trial, zero from the first bad prefix on. -/
def obsG (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (σ : Torus3D H.L → Bool) (A : ℝ)
    (Q : CutSys (Torus3D H.L) E) (B : Finset (Torus3D H.L)) (av : Torus3D H.L → ℝ) (β : ℝ) (k : ℕ) (ω : TileOmega P H T) : ℝ :=
  if goodM T st0 m σ A k ω then obsT T Q B av β (runTilePrefixK T (passSet T st0) st0 m σ A k ω) else 0

/-- The cascade of a slot of the tile stays in `K_0`. -/
lemma slot_K0 [PassFam] {T : TileConfig P H s l} {st0 : GlobalStageState H.L} {σ : Torus3D H.L → Bool} {A : ℝ} {k : ℕ}
    {ω : TileOmega P H T} : ∀ x ∈ (slotSt T st0 σ A k ω).remSlots, ∀ q ∈ cascadeDispBall T, x + q ∈ T.K_0 := by
  intro x hx q hq
  have h1 := (GapAPassG.runTilePrefix_slot_and_guard_invariants T st0 σ A k ω).1 x hx
  refine (T.hU_cascade_closed x h1 (x + q) ?_).2
  have e := (torusLinfDist_add_right H.L x q).trans (torusLinfDist_add_right H.L 0 q).symm
  rw [zero_add] at e
  rw [e]
  exact (mem_filter.1 hq).2

variable {T : TileConfig P H s l} {st0 : GlobalStageState H.L} {m : Torus3D H.L → ℝ} {σ : Torus3D H.L → Bool} {A C_pre : ℝ}
  {B_cap : ℕ} {β ζ η lo up bm : ℝ} {B : Finset (Torus3D H.L)} {av : Torus3D H.L → ℝ} {R C K₂ : ℝ} {p : ℕ}
  {Q : CutSys (Torus3D H.L) E}

/-- **The drift of a slot of the first trial, on every atom of the transcript.** -/
theorem slot_atom (fed : Finset (Torus3D H.L)) (hin : TrialIn T st0 m σ A C_pre) (hT : TileSm T C_pre B_cap β ζ η lo up bm)
    (hB : T.K_0 ⊆ B) (hav : ∀ k ≤ T.numSlots, ∀ ω, goodM T st0 m σ A k ω →
      AvOk T av ζ (runTilePrefixK T (passSet T st0) st0 m σ A k ω))
    (hR : 0 < R) (hQ : Q.Ok (rhoW (dT H.L) R (p + 1)) C) (hC : 2 ^ (p + 1) ≤ C) (hρ : Cuts (rhoW (dT H.L) R (p + 1)) C)
    (hl : ∀ a b, rhoW (dT H.L) R (p + 1) a b ≤ C * Q.tot a b)
    (hnear : ∀ x, ∀ q ∈ cascadeDispBall T, ∀ q' ∈ cascadeDispBall T, rhoW (dT H.L) R (p + 1) (x + q) (x + q') ≤ C)
    (hK₂ : kerK P C_pre ≤ K₂) (hK₂1 : 1 ≤ K₂)
    (hdr : 0 ≤ driftT T C_pre B_cap η lo up bm C (lamC (up / lo) η (kerK P C_pre) bm (p + 1)) K₂) {k : ℕ} (hk : k < T.numSlots) :
    let _ := trialFam T fed st0 m
    ∀ t : Fin (k + 1) → (c : TileCoord H.L T.numSlots T.U_phys (H.m - s)) →
      Option (TileVal H.L T.numSlots T.U_phys (H.m - s) c),
    ∑ ω ∈ univ.filter (fun ω => GapAPassG.prefixTranscript T st0 σ A k ω = t),
        (GapACond.tileP T).prob ω * obsG T st0 m σ A Q B av β (k + 1) ω ≤
      ∑ ω ∈ univ.filter (fun ω => GapAPassG.prefixTranscript T st0 σ A k ω = t), (GapACond.tileP T).prob ω *
        (obsG T st0 m σ A Q B av β k ω + driftT T C_pre B_cap η lo up bm C (lamC (up / lo) η (kerK P C_pre) bm (p + 1)) K₂ *
          (1 + C) / ((T.numSlots - k : ℕ) : ℝ) * (obsG T st0 m σ A Q B av β k ω + B.card)) := by
  classical
  intro F t
  set DR := driftT T C_pre B_cap η lo up bm C (lamC (up / lo) η (kerK P C_pre) bm (p + 1)) K₂ with hDR
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ 2 ^ (p + 1)).trans hC
  have htot : ∀ i j, 0 ≤ Q.tot i j := fun i j => sum_nonneg fun e _ => mul_nonneg (hQ.w0 e) (mul_nonneg (hQ.φ0 e i) (hQ.ψ0 e j))
  -- unstopped means good
  have hgood : ∀ j ω, (slotSt T st0 σ A j ω).stopped = false → goodM T st0 m σ A j ω := by
    intro j ω h
    have e : slotSt T st0 σ A j ω = runTilePrefixG T (passSet T st0) st0 m σ A j ω := trialFam_run T fed st0 m σ A j ω
    rw [e] at h
    exact (runTilePrefixG_unstopped T st0 m σ A ω j h).2
  have hrun : ∀ j ω, goodM T st0 m σ A j ω → slotSt T st0 σ A j ω = runTilePrefixK T (passSet T st0) st0 m σ A j ω :=
    fun j ω hg => goodM_run (R := fed) hg
  have hobs : ∀ j ω, obsG T st0 m σ A Q B av β j ω =
      if (slotSt T st0 σ A j ω).stopped = false then obsT T Q B av β (slotSt T st0 σ A j ω) else 0 := by
    intro j ω
    unfold obsG
    by_cases hg : goodM T st0 m σ A j ω
    · have e := hrun j ω hg
      rw [ite_eq_left hg, e, ite_eq_left hg.1]
    · rw [ite_eq_right hg, ite_eq_right fun h => hg (hgood j ω h)]
  have hpre : ∀ ω, (slotSt T st0 σ A k ω).stopped = false → TilePrestateCondKI P H T (KP T) A C_pre (slotSt T st0 σ A k ω) :=
    fun ω h => (trial_link (R := fed) hin hk (hgood k ω h)).2.1
  have hav' : ∀ ω, (slotSt T st0 σ A k ω).stopped = false → AvOk T av ζ (slotSt T st0 σ A k ω) := fun ω h => by
    have hg := hgood k ω h
    rw [hrun k ω hg]; exact hav k hk.le ω hg
  have hB' : ∀ ω, ∀ x ∈ (slotSt T st0 σ A k ω).remSlots, ∀ q ∈ cascadeDispBall T, x + q ∈ B := fun ω x hx q hq => hB (slot_K0 x hx q hq)
  -- the observable is not negative
  have hnn : ∀ ω, 0 ≤ obsG T st0 m σ A Q B av β k ω := by
    intro ω
    rw [hobs]
    split_ifs with hs
    · obtain ⟨ix, hix⟩ := exists_ix hs hk
      have h1 := (run_slotOk hs (hpre ω hs) hT (hB' ω) (hav' ω hs) hix (hk := hk)).con.pot_nn fun i j => sqM_nn _ _
      rw [sqM_mask] at h1
      exact wsum_nn htot h1
    · exact le_rfl
  have hn : (0 : ℝ) < ((T.numSlots - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  refine atom_le T st0 σ A hk (fun ω hs => ?_) (fun ω _ => ?_) (fun ω₁ ω₂ h => ?_) (fun ω hs => ?_) t
  · -- a stopped run stays stopped
    unfold obsG
    refine ite_eq_right fun hg => ?_
    have h1 : goodM T st0 m σ A k ω := ⟨runTilePrefixK_unstopped_of_le T st0 m σ A ω (Nat.le_succ k) hg.1,
      fun i hi => hg.2 i (hi.trans (Nat.le_succ k))⟩
    rw [hrun k ω h1, h1.1] at hs
    exact Bool.noConfusion hs
  · have := hnn ω
    positivity
  · rw [hobs, hobs, h k le_rfl]
  · have hon : obsG T st0 m σ A Q B av β k ω = obsT T Q B av β (slotSt T st0 σ A k ω) := by rw [hobs]; exact ite_eq_left hs
    obtain ⟨ix, hix⟩ := exists_ix hs hk
    have hcon := (run_slotOk hs (hpre ω hs) hT (hB' ω) (hav' ω hs) hix (hk := hk)).con
    have hb := fun i => bT_bd (hpre ω hs) hT.β0 hT.βq hT.ζ0 (hav' ω hs) i
    -- the source at the prefix
    have hsrc : wsum (rhoW (dT H.L) R (p + 1)) (boxK B (sqM (rawH T (slotSt T st0 σ A k ω)))) ≤
        C * obsG T st0 m σ A Q B av β k ω := by
      rw [hon]
      rw [sqM_mask] at hcon
      exact box_source (fun i j => add_nonneg zero_le_one (pow_nonneg (div_nonneg (dT_met.nn i j) hR.le) _)) hl hcon
        (boxK_nn fun i j => sqM_nn _ _) fun i => (hb i).1
    have key := slot_sum hs (hpre ω hs) hT (hB' ω) (hav' ω hs) hR hQ hC hρ hnear hK₂ hK₂1
      (add_le_add le_rfl hsrc) (fun i q => (postSt T st0 σ A k hk ω i q).stopped = false) (fun _ _ h => h) (hk := hk)
    have e1 : ∑ idx : Fin (T.numSlots - k), ∑ q, outW T st0 σ A k hk ω q *
        obsG T st0 m σ A Q B av β (k + 1) (ov T st0 σ A k hk ω idx q) =
        ∑ idx : Fin (T.numSlots - k), ∑ q, outW T st0 σ A k hk ω q *
          ((if (postSt T st0 σ A k hk ω idx q).stopped = false then obsT T Q B av β (postSt T st0 σ A k hk ω idx q) else 0) -
            obsT T Q B av β (slotSt T st0 σ A k ω)) +
          ((T.numSlots - k : ℕ) : ℝ) * obsG T st0 m σ A Q B av β k ω := by
      have e2 : ∀ idx : Fin (T.numSlots - k), ∑ q, outW T st0 σ A k hk ω q *
          obsG T st0 m σ A Q B av β (k + 1) (ov T st0 σ A k hk ω idx q) =
          ∑ q, outW T st0 σ A k hk ω q *
            ((if (postSt T st0 σ A k hk ω idx q).stopped = false then obsT T Q B av β (postSt T st0 σ A k hk ω idx q) else 0) -
              obsT T Q B av β (slotSt T st0 σ A k ω)) + obsG T st0 m σ A Q B av β k ω := by
        intro idx
        have e3 : obsG T st0 m σ A Q B av β k ω = ∑ q, outW T st0 σ A k hk ω q * obsT T Q B av β (slotSt T st0 σ A k ω) := by
          rw [← sum_mul, outW_sum, one_mul, hon]
        rw [e3, ← sum_add_distrib]
        exact sum_congr rfl fun q _ => by rw [hobs]; ring
      rw [sum_congr rfl fun idx _ => e2 idx, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [e1]
    have hY := hnn ω
    set Y := obsG T st0 m σ A Q B av β k ω with hYd
    have hc0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    have h2 : (B.card : ℝ) + C * Y ≤ (1 + C) * (Y + B.card) := by nlinarith [mul_nonneg hC0 hc0]
    have h3 := key.trans (mul_le_mul_of_nonneg_left h2 hdr)
    have e4 : ((T.numSlots - k : ℕ) : ℝ) * (Y + DR * (1 + C) / ((T.numSlots - k : ℕ) : ℝ) * (Y + B.card)) =
        DR * ((1 + C) * (Y + B.card)) + ((T.numSlots - k : ℕ) : ℝ) * Y := by field_simp; ring
    rw [e4]
    exact add_le_add h3 le_rfl

end Slot

end

end Anderson3D.Msd
