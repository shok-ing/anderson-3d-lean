import Anderson3D.GapLocStep

/-!
# Replay locality: the stored fields of the exact and the stored trial agree in the box

`eraseExact` forgets `rExact`.  Two free runs of the same trial whose entering states have the same
stored records, saved signs and masses in a box `B` containing the cascade range of the tile keep the
same slot list, marks and alarm, and the same stored records, signs and masses in `B`
(`discEq_iterFree`).  The inverse matrices and the cumulative records are not compared.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open AndersonTools

noncomputable section

/-- The stored part of a site record. -/
def eraseExact (d : SiteData) : SiteData := { d with rExact := 0 }

lemma eraseExact_eq_iff {d e : SiteData} : eraseExact d = eraseExact e ↔
    d.kind = e.kind ∧ d.a = e.a ∧ d.ℓ = e.ℓ ∧ d.rStored = e.rStored ∧ d.pending = e.pending ∧
      d.clockIdx = e.clockIdx := by
  cases d; cases e; simp [eraseExact]

/-- The cascade reads eligibility and signs only within its range of the root. -/
theorem bfsCascade_congr {L : ℕ} [NeZero L] (B_cap R0 : ℕ) {el el' : Finset (Torus3D L)}
    {σ₁ σ₂ f₁ f₂ : Torus3D L → Bool} (x : Torus3D L)
    (hel : ∀ z, ResetGeom.torusLinfDist L x z ≤ (B_cap + 1) * R0 → (z ∈ el ↔ z ∈ el'))
    (hσ : ∀ z, ResetGeom.torusLinfDist L x z ≤ (B_cap + 1) * R0 → σ₁ z = σ₂ z)
    (hf : ∀ z, ResetGeom.torusLinfDist L x z ≤ (B_cap + 1) * R0 → f₁ z = f₂ z) :
    bfsCascade B_cap R0 el σ₁ f₁ x = bfsCascade B_cap R0 el' σ₂ f₂ x := by
  let ini : CascadeState L := { marked := {x}, frontier := {x}, queried := {x}, aborted := false }
  let it₁ : ℕ → CascadeState L := fun k =>
    Nat.rec ini (fun _ prev => bfsCascadeWave B_cap R0 el σ₁ f₁ prev) k
  let it₂ : ℕ → CascadeState L := fun k =>
    Nat.rec ini (fun _ prev => bfsCascadeWave B_cap R0 el' σ₂ f₂ prev) k
  have key : ∀ k ≤ B_cap + 1, it₁ k = it₂ k ∧
      ∀ u ∈ (it₁ k).frontier, ResetGeom.torusLinfDist L x u ≤ k * R0 := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨rfl, fun u hu => ?_⟩
      have h0 : ResetGeom.torusLinfDist L x x = 0 := by
        simp [StageState.torusLinfDist_reset_eq_sweep, SweepCommit.torusLinfDist_self]
      rw [Finset.mem_singleton.mp hu, h0]; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      obtain ⟨he, hfr⟩ := ih (by omega)
      have h1 : it₁ (k + 1) = bfsCascadeWave B_cap R0 el σ₁ f₁ (it₁ k) := rfl
      have h2 : it₂ (k + 1) = bfsCascadeWave B_cap R0 el' σ₂ f₂ (it₁ k) := by rw [he]
      rw [h1, h2]
      generalize it₁ k = cs at hfr
      have hrange : ∀ u ∈ cs.frontier, ∀ z, ResetGeom.torusLinfDist L u z ≤ R0 →
          ResetGeom.torusLinfDist L x z ≤ (k + 1) * R0 := fun u hu z hz =>
        (Multiscale.torusLinfDist_triangle L x u z).trans (by have := hfr u hu; nlinarith)
      have hbig : (k + 1) * R0 ≤ (B_cap + 1) * R0 := Nat.mul_le_mul_right _ hk
      have hQ : (el.filter fun z => z ∉ cs.queried ∧ ∃ u ∈ cs.frontier, ResetGeom.torusLinfDist L u z ≤ R0) =
          el'.filter fun z => z ∉ cs.queried ∧ ∃ u ∈ cs.frontier, ResetGeom.torusLinfDist L u z ≤ R0 := by
        ext z
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hz, hq, u, hu, hd⟩
          exact ⟨(hel z ((hrange u hu z hd).trans hbig)).mp hz, hq, u, hu, hd⟩
        · rintro ⟨hz, hq, u, hu, hd⟩
          exact ⟨(hel z ((hrange u hu z hd).trans hbig)).mpr hz, hq, u, hu, hd⟩
      have hNQ : ∀ z ∈ el'.filter (fun z => z ∉ cs.queried ∧
          ∃ u ∈ cs.frontier, ResetGeom.torusLinfDist L u z ≤ R0),
          ResetGeom.torusLinfDist L x z ≤ (k + 1) * R0 := by
        intro z hz
        obtain ⟨_, _, u, hu, hd⟩ := Finset.mem_filter.mp hz
        exact hrange u hu z hd
      have hM : ((el'.filter fun z => z ∉ cs.queried ∧
            ∃ u ∈ cs.frontier, ResetGeom.torusLinfDist L u z ≤ R0).filter fun z => f₁ z ≠ σ₁ z) =
          (el'.filter fun z => z ∉ cs.queried ∧
            ∃ u ∈ cs.frontier, ResetGeom.torusLinfDist L u z ≤ R0).filter fun z => f₂ z ≠ σ₂ z :=
        Finset.filter_congr fun z hz => by
          rw [hf z ((hNQ z hz).trans hbig), hσ z ((hNQ z hz).trans hbig)]
      refine ⟨?_, ?_⟩
      · unfold bfsCascadeWave
        dsimp only
        rw [hQ, hM]
      · unfold bfsCascadeWave
        dsimp only
        split_ifs
        · intro u hu
          exact (hfr u hu).trans (Nat.mul_le_mul_right _ (Nat.le_succ k))
        · intro u hu; exact absurd hu (Finset.notMem_empty u)
        · intro u hu
          rw [hQ] at hu
          exact hNQ u (Finset.mem_filter.mp hu).1
  exact (key (B_cap + 1) le_rfl).1

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Same stored data in the box `B`. -/
structure DiscEq (T : TileConfig P H s l) (B : Finset (Torus3D H.L)) (X Y : TileExecState P H T) :
    Prop where
  idx : X.stepIdx = Y.stepIdx
  rem : X.remSlots = Y.remSlots
  stop : X.stopped = Y.stopped
  alarm : X.spatialAlarm = Y.spatialAlarm
  marks : X.marksSet = Y.marksSet
  site : ∀ i ∈ B, eraseExact (X.curSt.site i) = eraseExact (Y.curSt.site i)
  sign : ∀ i ∈ B, X.savedSign i = Y.savedSign i
  mass : ∀ i ∈ B, X.portMass i = Y.portMass i

/-- The box contains the cascade range of every slot. -/
def CascadeIn (T : TileConfig P H s l) (B : Finset (Torus3D H.L)) : Prop :=
  ∀ x ∈ T.Q_tile, ∀ z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 → z ∈ B

lemma CascadeIn.tile {T : TileConfig P H s l} {B : Finset (Torus3D H.L)} (h : CascadeIn T B)
    {x : Torus3D H.L} (hx : x ∈ T.Q_tile) : x ∈ B :=
  h x hx x (by rw [linf_self]; exact Nat.zero_le _)

lemma DiscEq.cascade {T : TileConfig P H s l} {B : Finset (Torus3D H.L)} (hB : CascadeIn T B)
    {X Y : TileExecState P H T} (h : DiscEq T B X Y) (ω : TileOmega P H T) {x : Torus3D H.L}
    (hx : x ∈ T.Q_tile) : slotCascade T ω X x = slotCascade T ω Y x := by
  refine bfsCascade_congr _ _ x (fun z hz => ?_) (fun z hz => h.sign z (hB x hx z hz)) fun z hz => ?_
  · obtain ⟨hk, _, _, _, hp, _⟩ := eraseExact_eq_iff.mp (h.site z (hB x hx z hz))
    simp only [Finset.mem_sdiff, GlobalStageState.activeSet, GlobalStageState.pendingSet,
      Finset.mem_filter, Finset.mem_univ, true_and, hk, hp]
  · unfold omegaFinalSign; rw [h.sign z (hB x hx z hz)]

/-- **One step keeps the stored data equal in the box.** -/
theorem DiscEq.step {T : TileConfig P H s l} {B : Finset (Torus3D H.L)} (hB : CascadeIn T B)
    (A_pass : ℝ) (ω : TileOmega P H T) {X Y : TileExecState P H T} (h : DiscEq T B X Y)
    (hsub : ∀ v ∈ X.remSlots, v ∈ T.Q_tile) (hk : X.stepIdx < T.numSlots) (hstop : X.stopped = false)
    (hrem : (omegaLehmer T ω ⟨X.stepIdx, hk⟩).val < X.remSlots.length) :
    DiscEq T B (clearStop (stepTileExec T A_pass ω X)) (clearStop (stepTileExec T A_pass ω Y)) := by
  have hkY : Y.stepIdx < T.numSlots := h.idx ▸ hk
  have hfin : (⟨X.stepIdx, hk⟩ : Fin T.numSlots) = ⟨Y.stepIdx, hkY⟩ := Fin.ext h.idx
  have hvalF : ∀ a b : Fin T.numSlots, a = b → (omegaLehmer T ω a).val = (omegaLehmer T ω b).val := by
    rintro a _ rfl; rfl
  have hval : (omegaLehmer T ω ⟨Y.stepIdx, hkY⟩).val = (omegaLehmer T ω ⟨X.stepIdx, hk⟩).val :=
    hvalF _ _ hfin.symm
  have hremY : (omegaLehmer T ω ⟨Y.stepIdx, hkY⟩).val < Y.remSlots.length := by
    rw [← h.rem, hval]; exact hrem
  obtain ⟨hRX, hEX⟩ := freeStep_cases T A_pass ω X hk hstop hrem
  obtain ⟨hRY, hEY⟩ := freeStep_cases T A_pass ω Y hkY (h.stop ▸ hstop) hremY
  have hxY : Y.remSlots[(omegaLehmer T ω ⟨Y.stepIdx, hkY⟩).val]'hremY =
      X.remSlots[(omegaLehmer T ω ⟨X.stepIdx, hk⟩).val]'hrem := by
    simp only [hval, h.rem]
  have hbit : omegaAuxBit T ω ⟨Y.stepIdx, hkY⟩ = omegaAuxBit T ω ⟨X.stepIdx, hk⟩ := by
    congr 1; exact hfin.symm
  rw [hxY, hbit] at hEY
  rw [hval, ← h.rem, ← hRX] at hRY
  have hiX : (clearStop (stepTileExec T A_pass ω X)).stepIdx = X.stepIdx + 1 := stepTileExec_stepIdx T A_pass ω X
  have hiY : (clearStop (stepTileExec T A_pass ω Y)).stepIdx = Y.stepIdx + 1 := stepTileExec_stepIdx T A_pass ω Y
  have hsX : (clearStop (stepTileExec T A_pass ω X)).stopped =
      (clearStop (stepTileExec T A_pass ω X)).spatialAlarm := rfl
  have hsY : (clearStop (stepTileExec T A_pass ω Y)).stopped =
      (clearStop (stepTileExec T A_pass ω Y)).spatialAlarm := rfl
  have hxQ := hsub _ (List.getElem_mem hrem)
  generalize clearStop (stepTileExec T A_pass ω X) = X' at *
  generalize clearStop (stepTileExec T A_pass ω Y) = Y' at *
  generalize omegaAuxBit T ω ⟨X.stepIdx, hk⟩ = ξ at *
  generalize X.remSlots[(omegaLehmer T ω ⟨X.stepIdx, hk⟩).val]'hrem = x at *
  have hxB := hB.tile hxQ
  have hrec := eraseExact_eq_iff.mp (h.site x hxB)
  have hcas := h.cascade hB ω hxQ
  have fin : X'.spatialAlarm = Y'.spatialAlarm → X'.marksSet = Y'.marksSet →
      (∀ i ∈ B, eraseExact (X'.curSt.site i) = eraseExact (Y'.curSt.site i)) →
      (∀ i ∈ B, X'.savedSign i = Y'.savedSign i) → (∀ i ∈ B, X'.portMass i = Y'.portMass i) →
      DiscEq T B X' Y' := fun ha hm hs hσ hma =>
    ⟨by rw [hiX, hiY, h.idx], hRY.symm, by rw [hsX, hsY, ha], ha, hm, hs, hσ, hma⟩
  cases hEX with
  | skip hkX hs1 hσ1 ha1 hm1 hk1 =>
    cases hEY with
    | skip hkY' hs2 hσ2 ha2 hm2 hk2 =>
      refine fin (by rw [ha1, ha2, h.alarm]) (by rw [hk1, hk2, h.marks]) (fun i hi => ?_)
        (fun i hi => ?_) fun i hi => ?_
      · rw [hs1, hs2]; exact h.site i hi
      · rw [hσ1, hσ2]; exact h.sign i hi
      · rw [hm1, hm2]; exact h.mass i hi
    | aux hn => exact absurd (hrec.1.symm.trans hkX) hn
    | flip hc => exact SiteKind.noConfusion (hc.symm.trans (hrec.1.symm.trans hkX))
    | cascade hc => exact SiteKind.noConfusion (hc.symm.trans (hrec.1.symm.trans hkX))
    | abort hc => exact SiteKind.noConfusion (hc.symm.trans (hrec.1.symm.trans hkX))
  | aux hnX haX hs1 hσ1 ha1 hm1 hk1 =>
    have hno : (Y.curSt.site x).kind = .coupled → T.allAux = false → False := fun hc hall => by
      rcases haX with h' | h'
      · exact SiteKind.noConfusion (h'.symm.trans (hrec.1.trans hc))
      · exact Bool.noConfusion (h'.symm.trans hall)
    cases hEY with
    | skip hkY' => exact absurd (hrec.1.trans hkY') hnX
    | aux _ _ hs2 hσ2 ha2 hm2 hk2 =>
      refine fin (by rw [ha1, ha2, h.alarm]) (by rw [hk1, hk2, h.marks]) (fun i hi => ?_)
        (fun i hi => ?_) fun i hi => ?_
      · rw [hs1, hs2]; dsimp only; split_ifs
        · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hrec
          refine eraseExact_eq_iff.mpr ⟨e1, ?_, e3, e4, e5, ?_⟩
          · change (X.curSt.site x).a + _ * (X.curSt.site x).ℓ * _ = (Y.curSt.site x).a + _ * (Y.curSt.site x).ℓ * _
            rw [e2, e3]
          · change (X.curSt.site x).clockIdx + 1 = (Y.curSt.site x).clockIdx + 1
            rw [e6]
        · exact h.site i hi
      · rw [hσ1, hσ2]; exact h.sign i hi
      · rw [hm1, hm2]; dsimp only; split_ifs
        · rfl
        · exact h.mass i hi
    | flip hc hall => exact (hno hc hall).elim
    | cascade hc hall => exact (hno hc hall).elim
    | abort hc hall => exact (hno hc hall).elim
  | flip hcX hall hl hs1 hσ1 ha1 hm1 hk1 =>
    cases hEY with
    | skip hkY' => exact SiteKind.noConfusion (hcX.symm.trans (hrec.1.trans hkY'))
    | aux _ ha =>
      rcases ha with h' | h'
      · exact SiteKind.noConfusion (hcX.symm.trans (hrec.1.trans h'))
      · exact Bool.noConfusion (h'.symm.trans hall)
    | flip _ _ _ hs2 hσ2 ha2 hm2 hk2 =>
      refine fin (by rw [ha1, ha2, h.alarm]) (by rw [hk1, hk2, h.marks]) (fun i hi => ?_)
        (fun i hi => ?_) fun i hi => ?_
      · rw [hs1, hs2]; dsimp only; split_ifs
        · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hrec
          rw [← h.sign x hxB]
          refine eraseExact_eq_iff.mpr ⟨e1, rfl, e3, ?_, e5, rfl⟩
          change (X.curSt.site x).rStored / (1 - ((_ - (X.curSt.site x).a : ℝ) : ℂ) * (X.curSt.site x).rStored) =
            (Y.curSt.site x).rStored / (1 - ((_ - (Y.curSt.site x).a : ℝ) : ℂ) * (Y.curSt.site x).rStored)
          rw [e2, e4]
        · exact h.site i hi
      · rw [hσ1, hσ2]; dsimp only; split_ifs
        · rw [h.sign x hxB]
        · exact h.sign i hi
      · rw [hm1, hm2]; dsimp only; split_ifs
        · rfl
        · exact h.mass i hi
    | cascade _ _ hl' => exact absurd hl' hl
    | abort _ _ hl' => exact absurd hl' hl
  | cascade hcX hall hl hab hs1 hσ1 ha1 hm1 hk1 =>
    cases hEY with
    | skip hkY' => exact SiteKind.noConfusion (hcX.symm.trans (hrec.1.trans hkY'))
    | aux _ ha =>
      rcases ha with h' | h'
      · exact SiteKind.noConfusion (hcX.symm.trans (hrec.1.trans h'))
      · exact Bool.noConfusion (h'.symm.trans hall)
    | flip _ _ hl' => exact absurd hl hl'
    | cascade _ _ _ _ hs2 hσ2 ha2 hm2 hk2 =>
      refine fin (by rw [ha1, ha2, hcas, h.marks]) (by rw [hk1, hk2, hcas, h.marks]) (fun i hi => ?_)
        (fun i hi => ?_) fun i hi => ?_
      · rw [hs1, hs2, hcas]; dsimp only; split_ifs
        · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := eraseExact_eq_iff.mp (h.site i hi)
          refine eraseExact_eq_iff.mpr ⟨rfl, ?_, e3, e4, e5, rfl⟩
          dsimp only
          unfold omegaFinalSign; rw [h.sign i hi]
        · exact h.site i hi
      · rw [hσ1, hσ2]; exact h.sign i hi
      · rw [hm1, hm2, hcas]; dsimp only; split_ifs
        · rfl
        · exact h.mass i hi
    | abort _ _ _ hab' => rw [← hcas, hab] at hab'; exact Bool.noConfusion hab'
  | abort hcX hall hl hab hs1 hσ1 ha1 hm1 hk1 =>
    cases hEY with
    | skip hkY' => exact SiteKind.noConfusion (hcX.symm.trans (hrec.1.trans hkY'))
    | aux _ ha =>
      rcases ha with h' | h'
      · exact SiteKind.noConfusion (hcX.symm.trans (hrec.1.trans h'))
      · exact Bool.noConfusion (h'.symm.trans hall)
    | flip _ _ hl' => exact absurd hl hl'
    | cascade _ _ _ hab' => rw [← hcas, hab] at hab'; exact Bool.noConfusion hab'
    | abort _ _ _ _ hs2 hσ2 ha2 hm2 hk2 =>
      refine fin (by rw [ha1, ha2]) (by rw [hk1, hk2, h.marks]) (fun i hi => ?_)
        (fun i hi => ?_) fun i hi => ?_
      · rw [hs1, hs2]; exact h.site i hi
      · rw [hσ1, hσ2]; exact h.sign i hi
      · rw [hm1, hm2]; exact h.mass i hi

/-- **The stored data of two free runs agree in the box at every prefix.** -/
theorem discEq_iterFree {T : TileConfig P H s l} {B : Finset (Torus3D H.L)} (hB : CascadeIn T B)
    (A_pass : ℝ) (ω : TileOmega P H T) {X Y : TileExecState P H T} (h : DiscEq T B X Y)
    (h0 : X.stepIdx = 0) (hst : X.stopped = X.spatialAlarm) (hrs : X.remSlots = T.slotList) (k : ℕ)
    (hk : k ≤ T.numSlots) : DiscEq T B (iterFree T A_pass ω X k) (iterFree T A_pass ω Y k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have I := ih (by omega)
    have hidx := iterFree_stepIdx T A_pass ω X h0 k
    have hs := iterFree_stopped T A_pass ω X hst k
    rw [iterFree_succ, iterFree_succ]
    cases hal : (iterFree T A_pass ω X k).spatialAlarm
    · have S := slotInv_iterFree T A_pass ω X h0 hst hrs k (by omega) hal
      have hkk : (iterFree T A_pass ω X k).stepIdx < T.numSlots := by omega
      refine I.step hB A_pass ω S.sub hkk (hs.trans hal) ?_
      have h' := (omegaLehmer T ω ⟨(iterFree T A_pass ω X k).stepIdx, hkk⟩).isLt
      rw [S.len]; dsimp only at h'; omega
    · -- stopped: only the step counter moves
      have hstopE : ∀ Z : TileExecState P H T, Z.stopped = true →
          stepTileExec T A_pass ω Z = { Z with stepIdx := Z.stepIdx + 1 } := by
        intro Z hZ; unfold stepTileExec; simp only [hZ, ↓reduceIte]; split_ifs <;> rfl
      have hsX := hs.trans hal
      rw [hstopE _ hsX, hstopE _ (I.stop ▸ hsX)]
      exact ⟨congrArg (· + 1) I.idx, I.rem, I.alarm, I.alarm, I.marks, I.site, I.sign, I.mass⟩

end

end Anderson3D.GapLoc
