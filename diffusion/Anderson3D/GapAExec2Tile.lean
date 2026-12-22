import Anderson3D.GapAExec2

/-!
# Part A: exact description of one tile trial (free run, arbitrary entering masses)

`runTileFreeM_inv`: as long as no spatial alarm was raised, after `k ≤ N` steps every site is in
exactly one of four situations (`SiteRes`), relative to its data `pre` after the preconversion:

* `keep`: untouched (not yet processed, not a slot, or terminal);
* `coup`: a processed coupled slot, updated once by `coupledSlotUpdate`, not a late reversal; mass `q`;
* `aux`: a processed auxiliary slot, updated once by `auxSlotUpdate`; mass `q`;
* `term`: installed by a late cascade, with the revealed sign `omegaFinalSign T σ₀ ω`; mass `0`.

No assumption on the sample `ω` is used, and none on the entering masses.
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Updated data of a coupled slot. -/
def coupUpd (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) (sd : SiteData) (b f : Bool) : SiteData :=
  (coupledSlotUpdate P H s sd b f).1

/-- Updated data of an auxiliary slot. -/
def auxUpd (P : ScaleParams) (t : ℝ) (sd : SiteData) (ξ : Bool) : SiteData :=
  (auxSlotUpdate P t sd ξ 0).1

/-- The late-reversal condition at a slot. -/
def LateRev (T : TileConfig P H s l) (ω : TileOmega P H T) (v : Torus3D H.L) : Prop :=
  T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω v = true

/-- Situation of the site `v` (data and mass) when the slots `rem` remain to be processed. -/
inductive SiteRes (T : TileConfig P H s l) (σ₀ : Torus3D H.L → Bool) (ω : TileOmega P H T)
    (rem : List (Torus3D H.L)) (pre : SiteData) (m0 : ℝ) (v : Torus3D H.L) : SiteData → ℝ → Prop
  | keep (h : v ∈ T.slotList → v ∈ rem ∨ pre.kind = .terminal) : SiteRes T σ₀ ω rem pre m0 v pre m0
  | coup (hs : v ∈ T.slotList) (hr : v ∉ rem) (hk : pre.kind = .coupled) (hrev : ¬ LateRev T ω v) :
      SiteRes T σ₀ ω rem pre m0 v (coupUpd P H s pre (σ₀ v) (omegaNextFlip T ω v)) P.q
  | aux (hs : v ∈ T.slotList) (hr : v ∉ rem) (hk : pre.kind = .auxiliary) (ξ : Bool) :
      SiteRes T σ₀ ω rem pre m0 v (auxUpd P T.t pre ξ) P.q
  | term (x : Torus3D H.L) (hx : x ∈ T.slotList) (hrev : LateRev T ω x)
      (hd : ResetGeom.torusLinfDist H.L x v ≤ (T.B_cap + 1) * T.R0) (hk : pre.kind ≠ .terminal)
      (hp : pre.pending = false) (sd : SiteData) (h1 : sd.kind = .terminal) (h2 : sd.pending = false)
      (h3 : sd.a = P.σ * Anderson3D.signVal (omegaFinalSign T σ₀ ω v)) :
      SiteRes T σ₀ ω rem pre m0 v sd 0

/-- Invariant of the trial (components: remaining slots, site data, masses, saved signs, reads). -/
structure TileInv (T : TileConfig P H s l) (σ₀ : Torus3D H.L → Bool) (ω : TileOmega P H T)
    (pre : Torus3D H.L → SiteData) (m0 : Torus3D H.L → ℝ) (rem : List (Torus3D H.L))
    (cur : Torus3D H.L → SiteData) (pm : Torus3D H.L → ℝ) (sv : Torus3D H.L → Bool)
    (reads : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) : Prop where
  rem_sub : ∀ v ∈ rem, v ∈ T.slotList
  rem_nd : rem.Nodup
  sign_late : T.isLate = true → 1 ≤ s → ∀ v, sv v = σ₀ v
  sign_rem : ∀ v ∈ rem, sv v = σ₀ v
  sign_coup : ∀ v ∈ T.slotList, v ∉ rem → (cur v).kind = .coupled →
    sv v = xor (σ₀ v) (omegaNextFlip T ω v)
  sign_other : ∀ v, (v ∉ T.slotList ∨ (pre v).kind ≠ .coupled) → sv v = σ₀ v
  site : ∀ v, SiteRes T σ₀ ω rem (pre v) (m0 v) v (cur v) (pm v)
  /-- A read flip belongs to a terminal site or is the next flip of a processed coupled slot
  (`false` in the late regime). -/
  reads_ok : ∀ z r, TileCoord.phys z r ∈ reads → (cur z.1).kind = .terminal ∨
    (r.val = 0 ∧ z.1 ∈ T.slotList ∧ z.1 ∉ rem ∧ (cur z.1).kind = .coupled ∧ ¬ LateRev T ω z.1)

section Lemmas

variable {T : TileConfig P H s l} {σ₀ : Torus3D H.L → Bool} {ω : TileOmega P H T}
  {rem : List (Torus3D H.L)}

lemma SiteRes.pre_nonterm {pre sd : SiteData} {m0 m : ℝ} {v : Torus3D H.L}
    (h : SiteRes T σ₀ ω rem pre m0 v sd m) (hsd : sd.kind ≠ .terminal) : pre.kind ≠ .terminal := by
  cases h with
  | keep h => exact hsd
  | coup hs hr hk hrev => rw [hk]; exact fun h => by cases h
  | aux hs hr hk ξ => rw [hk]; exact fun h => by cases h
  | term x hx hrev hd hk hp sd h1 h2 h3 => exact hk

lemma SiteRes.pending_eq {pre sd : SiteData} {m0 m : ℝ} {v : Torus3D H.L}
    (h : SiteRes T σ₀ ω rem pre m0 v sd m) : sd.pending = pre.pending := by
  cases h with
  | keep h => rfl
  | coup hs hr hk hrev => rfl
  | aux hs hr hk ξ => rfl
  | term x hx hrev hd hk hp sd h1 h2 h3 => rw [h2, hp]

/-- A remaining nonterminal slot is untouched. -/
lemma SiteRes.untouched {pre sd : SiteData} {m0 m : ℝ} {v : Torus3D H.L}
    (h : SiteRes T σ₀ ω rem pre m0 v sd m) (hv : v ∈ rem) (hsd : sd.kind ≠ .terminal) :
    sd = pre ∧ m = m0 := by
  cases h with
  | keep h => exact ⟨rfl, rfl⟩
  | coup hs hr hk hrev => exact absurd hv hr
  | aux hs hr hk ξ => exact absurd hv hr
  | term x hx hrev hd hk hp sd h1 h2 h3 => exact absurd h1 hsd

/-- Dropping a slot `x ≠ v`, or a terminal slot, from the remaining list. -/
lemma SiteRes.drop {pre sd : SiteData} {m0 m : ℝ} {v : Torus3D H.L} {rem' : List (Torus3D H.L)}
    (h : SiteRes T σ₀ ω rem pre m0 v sd m) (hsub : ∀ z ∈ rem', z ∈ rem)
    (hx : v ∈ rem → v ∈ rem' ∨ sd.kind = .terminal) : SiteRes T σ₀ ω rem' pre m0 v sd m := by
  cases h with
  | keep h => exact .keep fun hs => (h hs).elim (fun h' => hx h') Or.inr
  | coup hs hr hk hrev => exact .coup hs (fun h' => hr (hsub _ h')) hk hrev
  | aux hs hr hk ξ => exact .aux hs (fun h' => hr (hsub _ h')) hk ξ
  | term x hx hrev hd hk hp sd h1 h2 h3 => exact .term x hx hrev hd hk hp sd h1 h2 h3

lemma omegaFinalSign_congr (T : TileConfig P H s l) (ω : TileOmega P H T) {f g : Torus3D H.L → Bool}
    {v : Torus3D H.L} (h : f v = g v) : omegaFinalSign T f ω v = omegaFinalSign T g ω v := by
  unfold omegaFinalSign; rw [h]

lemma mem_eraseIdx_nodup {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup) (i : ℕ)
    (hi : i < L.length) (v : α) : v ∈ L.eraseIdx i ↔ v ∈ L ∧ v ≠ L[i] := by
  rw [← List.Nodup.erase_getElem hnd i hi, List.Nodup.mem_erase_iff hnd]
  exact and_comm

/-- The root of a cascade is queried. -/
lemma bfsCascade_root {L : ℕ} [NeZero L] (B_cap R0 : ℕ) (el : Finset (Torus3D L))
    (sv fs : Torus3D L → Bool) (root : Torus3D L) :
    root ∈ (bfsCascade B_cap R0 el sv fs root).queried := by
  unfold bfsCascade
  generalize B_cap + 1 = n
  induction n with
  | zero => exact Finset.mem_singleton_self _
  | succ n ih =>
    dsimp only at ih ⊢
    unfold bfsCascadeWave
    dsimp only
    split_ifs
    · exact ih
    · exact Finset.mem_union_left _ ih
    · exact Finset.mem_union_left _ ih

end Lemmas

section Step

variable {T : TileConfig P H s l} {σ₀ : Torus3D H.L → Bool} {ω : TileOmega P H T}
  {pre : Torus3D H.L → SiteData} {m0 : Torus3D H.L → ℝ} {rem rem' : List (Torus3D H.L)}
  {cur : Torus3D H.L → SiteData} {pm : Torus3D H.L → ℝ} {sv : Torus3D H.L → Bool}
  {reads reads' : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))} {x : Torus3D H.L}

/-- Reads: only slot coordinates were added. -/
def OnlySlotReads (reads reads' : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) : Prop :=
  ∀ z r, TileCoord.phys z r ∈ reads' → TileCoord.phys z r ∈ reads

/-- Processing a terminal slot. -/
lemma TileInv.step_terminal (h : TileInv T σ₀ ω pre m0 rem cur pm sv reads)
    (hrem' : ∀ v, v ∈ rem' ↔ v ∈ rem ∧ v ≠ x) (hnd : rem'.Nodup)
    (hterm : (cur x).kind = .terminal) (hrd : OnlySlotReads reads reads') :
    TileInv T σ₀ ω pre m0 rem' cur pm sv reads' where
  rem_sub v hv := h.rem_sub v ((hrem' v).1 hv).1
  rem_nd := hnd
  sign_late := h.sign_late
  sign_rem v hv := h.sign_rem v ((hrem' v).1 hv).1
  sign_coup v hv hr hk := h.sign_coup v hv (fun h' => hr ((hrem' v).2 ⟨h', fun e => by
    rw [e, hterm] at hk; cases hk⟩)) hk
  sign_other := h.sign_other
  site v := (h.site v).drop (fun z hz => ((hrem' z).1 hz).1) fun hv => by
    by_cases hvx : v = x
    · exact Or.inr (hvx ▸ hterm)
    · exact Or.inl ((hrem' v).2 ⟨hv, hvx⟩)
  reads_ok z r hz := (h.reads_ok z r (hrd z r hz)).imp_right fun ⟨a, b, c, d⟩ =>
    ⟨a, b, fun h' => c ((hrem' _).1 h').1, d⟩

/-- Processing an auxiliary slot. -/
lemma TileInv.step_aux (h : TileInv T σ₀ ω pre m0 rem cur pm sv reads)
    (hrem' : ∀ v, v ∈ rem' ↔ v ∈ rem ∧ v ≠ x) (hnd : rem'.Nodup) (hx : x ∈ rem)
    (hk : (cur x).kind = .auxiliary) (ξ : Bool) (hrd : OnlySlotReads reads reads') :
    TileInv T σ₀ ω pre m0 rem' (fun i => if i = x then auxUpd P T.t (cur x) ξ else cur i)
      (fun i => if i = x then P.q else pm i) sv reads' := by
  obtain ⟨hcx, _⟩ := (h.site x).untouched hx (by rw [hk]; exact fun h => by cases h)
  have hkx : ∀ v, (if v = x then auxUpd P T.t (cur x) ξ else cur v).kind = (cur v).kind := by
    intro v; split_ifs with hv
    · rw [hv]; rfl
    · rfl
  refine ⟨fun v hv => h.rem_sub v ((hrem' v).1 hv).1, hnd, h.sign_late,
    fun v hv => h.sign_rem v ((hrem' v).1 hv).1, fun v hv hr hkv => ?_, h.sign_other, fun v => ?_,
    fun z r hz => ?_⟩
  · rw [hkx] at hkv
    exact h.sign_coup v hv (fun h' => hr ((hrem' v).2 ⟨h', fun e => by
      rw [e, hk] at hkv; cases hkv⟩)) hkv
  · by_cases hv : v = x
    · subst hv
      simp only [↓reduceIte]
      rw [hcx]
      exact .aux (h.rem_sub v hx) (fun h' => ((hrem' v).1 h').2 rfl) (hcx ▸ hk) ξ
    · simp only [hv, ↓reduceIte]
      exact (h.site v).drop (fun z hz => ((hrem' z).1 hz).1) fun h' => Or.inl ((hrem' v).2 ⟨h', hv⟩)
  · rw [hkx]
    exact (h.reads_ok z r (hrd z r hz)).imp_right fun ⟨a, b, c, d⟩ =>
      ⟨a, b, fun h' => c ((hrem' _).1 h').1, d⟩

/-- Processing a coupled slot that is not a late reversal. -/
lemma TileInv.step_coupled (h : TileInv T σ₀ ω pre m0 rem cur pm sv reads)
    (hrem' : ∀ v, v ∈ rem' ↔ v ∈ rem ∧ v ≠ x) (hnd : rem'.Nodup) (hx : x ∈ rem)
    (hk : (cur x).kind = .coupled) (hrev : ¬ LateRev T ω x)
    (hrd : ∀ z r, TileCoord.phys z r ∈ reads' → TileCoord.phys z r ∈ reads ∨ (z.1 = x ∧ r.val = 0)) :
    TileInv T σ₀ ω pre m0 rem'
      (fun i => if i = x then coupUpd P H s (cur x) (sv x) (omegaNextFlip T ω x) else cur i)
      (fun i => if i = x then P.q else pm i)
      (fun i => if i = x then xor (sv x) (omegaNextFlip T ω x) else sv i) reads' := by
  obtain ⟨hcx, _⟩ := (h.site x).untouched hx (by rw [hk]; exact fun h => by cases h)
  have hsx := h.sign_rem x hx
  have hkx : ∀ v, (if v = x then coupUpd P H s (cur x) (sv x) (omegaNextFlip T ω x) else cur v).kind =
      (cur v).kind := by
    intro v; split_ifs with hv
    · rw [hv]; rfl
    · rfl
  refine ⟨fun v hv => h.rem_sub v ((hrem' v).1 hv).1, hnd, fun hl h1 v => ?_, fun v hv => ?_,
    fun v hv hr hkv => ?_, fun v hv => ?_, fun v => ?_, fun z r hz => ?_⟩
  · split_ifs with hv
    · have hf : omegaNextFlip T ω x = false := by
        cases hf : omegaNextFlip T ω x
        · rfl
        · exact absurd ⟨hl, h1, hf⟩ hrev
      rw [hf, Bool.xor_false, hsx, hv]
    · exact h.sign_late hl h1 v
  · rw [ite_eq_right ((hrem' v).1 hv).2]; exact h.sign_rem v ((hrem' v).1 hv).1
  · rw [hkx] at hkv
    split_ifs with hvx
    · rw [hsx, hvx]
    · exact h.sign_coup v hv (fun h' => hr ((hrem' v).2 ⟨h', hvx⟩)) hkv
  · rw [ite_eq_right]
    · exact h.sign_other v hv
    · intro e
      rcases hv with hv | hv
      · exact hv (e ▸ h.rem_sub x hx)
      · exact hv (by rw [e, ← hcx]; exact hk)
  · by_cases hv : v = x
    · subst hv
      simp only [↓reduceIte]
      rw [hcx, hsx]
      exact .coup (h.rem_sub v hx) (fun h' => ((hrem' v).1 h').2 rfl) (hcx ▸ hk) hrev
    · simp only [hv, ↓reduceIte]
      exact (h.site v).drop (fun z hz => ((hrem' z).1 hz).1) fun h' => Or.inl ((hrem' v).2 ⟨h', hv⟩)
  · rw [hkx]
    rcases hrd z r hz with h' | ⟨hzx, hr0⟩
    · exact (h.reads_ok z r h').imp_right fun ⟨a, b, c, d⟩ =>
        ⟨a, b, fun h' => c ((hrem' _).1 h').1, d⟩
    · rw [hzx]
      exact Or.inr ⟨hr0, h.rem_sub x hx, fun h' => ((hrem' x).1 h').2 rfl, hk, hrev⟩

/-- A late cascade from the coupled slot `x`, installing the sites of `Z`. -/
lemma TileInv.step_cascade (h : TileInv T σ₀ ω pre m0 rem cur pm sv reads)
    (hrem' : ∀ v, v ∈ rem' ↔ v ∈ rem ∧ v ≠ x) (hnd : rem'.Nodup) (hx : x ∈ rem)
    (hk : (cur x).kind = .coupled) (hpx : (cur x).pending = false) (hrev : LateRev T ω x)
    (Z : Finset (Torus3D H.L)) (hxZ : x ∈ Z)
    (hZ : ∀ z ∈ Z, z = x ∨ ((cur z).kind ≠ .terminal ∧ (cur z).pending = false))
    (hZd : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0)
    (hrd : ∀ z r, TileCoord.phys z r ∈ reads' → TileCoord.phys z r ∈ reads ∨ z.1 ∈ Z) :
    TileInv T σ₀ ω pre m0 rem'
      (fun i => if i ∈ Z then
        { cur i with kind := .terminal, a := P.σ * Anderson3D.signVal (omegaFinalSign T sv ω i),
                     clockIdx := H.m } else cur i)
      (fun i => if i ∈ Z then 0 else pm i) sv reads' := by
  have hZ' : ∀ z ∈ Z, (cur z).kind ≠ .terminal ∧ (cur z).pending = false := fun z hz => by
    rcases hZ z hz with rfl | h'
    · exact ⟨by rw [hk]; exact (fun h => by cases h), hpx⟩
    · exact h'
  refine ⟨fun v hv => h.rem_sub v ((hrem' v).1 hv).1, hnd, h.sign_late,
    fun v hv => h.sign_rem v ((hrem' v).1 hv).1, fun v hv hr hkv => ?_, h.sign_other, fun v => ?_,
    fun z r hz => ?_⟩
  · dsimp only at hkv
    split_ifs at hkv with hvZ
    exact h.sign_coup v hv (fun h' => hr ((hrem' v).2 ⟨h', fun e => hvZ (e ▸ hxZ)⟩)) hkv
  · by_cases hvZ : v ∈ Z
    · simp only [hvZ, ↓reduceIte]
      refine .term x (h.rem_sub x hx) hrev (hZd v hvZ) ((h.site v).pre_nonterm (hZ' v hvZ).1)
        ((h.site v).pending_eq ▸ (hZ' v hvZ).2) _ rfl (hZ' v hvZ).2 ?_
      dsimp only
      rw [omegaFinalSign_congr T ω (h.sign_late hrev.1 hrev.2.1 v)]
    · simp only [hvZ, ↓reduceIte]
      exact (h.site v).drop (fun z hz => ((hrem' z).1 hz).1) fun h' =>
        Or.inl ((hrem' v).2 ⟨h', fun e => hvZ (e ▸ hxZ)⟩)
  · by_cases hzZ : z.1 ∈ Z
    · left; simp only [hzZ, ↓reduceIte]
    · simp only [hzZ, ↓reduceIte]
      rcases hrd z r hz with h' | h'
      · exact (h.reads_ok z r h').imp_right fun ⟨a, b, c, d⟩ =>
          ⟨a, b, fun h' => c ((hrem' _).1 h').1, d⟩
      · exact absurd h' hzZ

end Step

/-! ## The whole trial -/

/-- The invariant for an execution state. -/
def StInv (T : TileConfig P H s l) (σ₀ : Torus3D H.L → Bool) (ω : TileOmega P H T)
    (pre : Torus3D H.L → SiteData) (m0 : Torus3D H.L → ℝ) (st : TileExecState P H T) : Prop :=
  TileInv T σ₀ ω pre m0 st.remSlots st.curSt.site st.portMass st.savedSign st.readCoords ∧
    st.remSlots.length + st.stepIdx = T.numSlots

/-- **One unstopped step without alarm preserves the invariant.** -/
theorem stInv_step (T : TileConfig P H s l) (σ₀ : Torus3D H.L → Bool) (ω : TileOmega P H T)
    (pre : Torus3D H.L → SiteData) (m0 : Torus3D H.L → ℝ) (A_pass : ℝ)
    (hslot : ∀ v ∈ T.slotList, (pre v).kind = .coupled → T.allAux = false ∧ (pre v).pending = false)
    (st : TileExecState P H T) (h : StInv T σ₀ ω pre m0 st) (hk : st.stepIdx < T.numSlots)
    (hstop : st.stopped = false) (hal : (stepTileExec T A_pass ω st).spatialAlarm = false) :
    StInv T σ₀ ω pre m0 (stepTileExec T A_pass ω st) := by
  obtain ⟨hI, hlen⟩ := h
  have hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length := by
    have hlt := (omegaLehmer T ω ⟨st.stepIdx, hk⟩).isLt
    dsimp only at hlt; omega
  revert hal
  unfold stepTileExec
  simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem]
  set x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem with hx_def
  have hx : x ∈ st.remSlots := List.getElem_mem hrem
  have hrem' : ∀ v, v ∈ st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val ↔
      v ∈ st.remSlots ∧ v ≠ x := mem_eraseIdx_nodup hI.rem_nd _ hrem
  have hnd : (st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val).Nodup :=
    hI.rem_nd.sublist (List.eraseIdx_sublist _ _)
  have hlen' : (st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val).length +
      (st.stepIdx + 1) = T.numSlots := by
    rw [List.length_eraseIdx_of_lt hrem]; omega
  have hrd1 : OnlySlotReads st.readCoords (insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords) := by
    intro z r hz
    rcases Finset.mem_insert.mp hz with h' | h'
    · cases h'
    · exact h'
  by_cases hterm : (st.curSt.site x).kind = .terminal
  · simp only [hterm, ↓reduceIte]
    exact fun _ => ⟨hI.step_terminal hrem' hnd hterm hrd1, hlen'⟩
  · simp only [hterm, ↓reduceIte]
    obtain ⟨hcx, _⟩ := (hI.site x).untouched hx hterm
    by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
    · simp only [haux, ↓reduceIte]
      have hka : (st.curSt.site x).kind = .auxiliary := by
        rcases haux with h' | h'
        · exact h'
        · cases hkk : (st.curSt.site x).kind with
          | auxiliary => rfl
          | terminal => exact absurd hkk hterm
          | coupled =>
            have := (hslot x (hI.rem_sub x hx) (hcx ▸ hkk)).1
            rw [h'] at this; cases this
      exact fun _ => ⟨hI.step_aux hrem' hnd hx hka _ hrd1, hlen'⟩
    · simp only [haux, ↓reduceIte]
      have hkc : (st.curSt.site x).kind = .coupled := by
        cases hkk : (st.curSt.site x).kind with
        | auxiliary => exact absurd (Or.inl hkk) haux
        | terminal => exact absurd hkk hterm
        | coupled => rfl
      have hrd2 : ∀ z r, TileCoord.phys z r ∈ (if hx : x ∈ T.U_phys then
            insert (TileCoord.phys ⟨x, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩)
              (insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords)
          else insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords) →
          TileCoord.phys z r ∈ st.readCoords ∨ (z.1 = x ∧ r.val = 0) := by
        intro z r hz
        split_ifs at hz with hxU
        · rcases Finset.mem_insert.mp hz with h' | h'
          · injection h' with h1 h2
            exact Or.inr ⟨congrArg Subtype.val h1, congrArg Fin.val h2⟩
          · exact Or.inl (hrd1 z r h')
        · exact Or.inl (hrd1 z r hz)
      by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
      · simp only [hrev, and_self, ↓reduceIte]
        cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
            (omegaFinalSign T st.savedSign ω) x).aborted
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro _
          have hinv := bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega)
            (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω) x
          refine ⟨hI.step_cascade hrem' hnd hx hkc
            (by rw [hcx]; exact (hslot x (hI.rem_sub x hx) (hcx ▸ hkc)).2) hrev _
            (bfsCascade_root _ _ _ _ _ _) (fun z hz => ?_) hinv.2.1 (fun z r hz => ?_), hlen'⟩
          · refine (hinv.1 z hz).imp_right fun h' => ?_
            obtain ⟨ha, hp⟩ := Finset.mem_sdiff.mp h'
            simp only [GlobalStageState.activeSet, GlobalStageState.pendingSet, Finset.mem_filter,
              Finset.mem_univ, true_and, not_and, Bool.not_eq_true] at ha hp
            exact ⟨ha, hp ha⟩
          · rcases Finset.mem_union.mp hz with h' | h'
            · rcases hrd2 z r h' with h'' | ⟨h'', _⟩
              · exact Or.inl h''
              · exact Or.inr (h'' ▸ bfsCascade_root _ _ _ _ _ _)
            · have := (Finset.mem_filter.mp h').2
              exact Or.inr (of_decide_eq_true this)
        · simp only [↓reduceIte]; exact fun h' => by cases h'
      · simp only [hrev, ↓reduceIte]
        exact fun _ => ⟨hI.step_coupled hrem' hnd hx hkc hrev hrd2, hlen'⟩

/-- Data of `v` after the preconversion. -/
def preSiteM (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (v : Torus3D H.L) : SiteData :=
  if v ∈ T.preconvSet st0 then preconvertSite (mass0 v * T.t) (st0.site v) else st0.site v

lemma preconvertSite_ne_coupled (t : ℝ) (sd : SiteData) : (preconvertSite t sd).kind ≠ .coupled := by
  unfold preconvertSite
  split_ifs with h
  · exact fun h => by cases h
  · exact h

lemma preSiteM_pending (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (v : Torus3D H.L) : (preSiteM T st0 mass0 v).pending = (st0.site v).pending := by
  unfold preSiteM; split_ifs
  · exact preconvertSite_pending _ _
  · rfl

lemma preSiteM_terminal (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (v : Torus3D H.L) : (preSiteM T st0 mass0 v).kind = .terminal ↔ (st0.site v).kind = .terminal := by
  unfold preSiteM; split_ifs
  · exact preconvertSite_kind_terminal_iff _ _
  · exact Iff.rfl

/-- A site still coupled after the preconversion was not converted. -/
lemma preSiteM_coupled {T : TileConfig P H s l} {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}
    {v : Torus3D H.L} (h : (preSiteM T st0 mass0 v).kind = .coupled) :
    v ∉ T.preconvSet st0 ∧ preSiteM T st0 mass0 v = st0.site v := by
  unfold preSiteM at h ⊢
  split_ifs at h ⊢ with hv
  · exact absurd h (preconvertSite_ne_coupled _ _)
  · exact ⟨hv, rfl⟩

/-- A slot still coupled after the preconversion: ordinary tile, site not pending. -/
lemma preSiteM_slot {T : TileConfig P H s l} {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}
    (v : Torus3D H.L) (hv : v ∈ T.slotList) (h : (preSiteM T st0 mass0 v).kind = .coupled) :
    T.allAux = false ∧ (preSiteM T st0 mass0 v).pending = false := by
  obtain ⟨hnp, heq⟩ := preSiteM_coupled h
  rw [heq] at h ⊢
  have hQ : v ∈ T.Q_tile := List.mem_toFinset.mpr hv
  have hact : v ∈ st0.activeSet := by simp [GlobalStageState.activeSet, h]
  unfold TileConfig.preconvSet at hnp
  cases ha : T.allAux
  · refine ⟨rfl, ?_⟩
    rw [ha] at hnp
    simp only [Bool.false_eq_true, ↓reduceIte] at hnp
    cases hp : (st0.site v).pending
    · rfl
    · exact absurd (Finset.mem_inter.mpr ⟨hQ, Finset.mem_union_left _
        (by simp [GlobalStageState.pendingSet, h, hp])⟩) hnp
  · rw [ha] at hnp
    exact absurd (Finset.mem_inter.mpr ⟨hQ, hact⟩) hnp

/-- Entering port mass. -/
def preMass (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ) (v : Torus3D H.L) : ℝ :=
  if v ∈ st0.activeSet then mass0 v else 0

lemma runTileFreeM_stopped (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T) (k : ℕ) :
    (runTileFreeM T st0 mass0 σ₀ A_pass k ω).stopped =
      (runTileFreeM T st0 mass0 σ₀ A_pass k ω).spatialAlarm := by
  cases k <;> rfl

lemma runTileFreeM_stepIdx (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T) (k : ℕ) :
    (runTileFreeM T st0 mass0 σ₀ A_pass k ω).stepIdx = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact (stepTileExec_stepIdx T A_pass ω _).trans (congrArg (· + 1) ih)

/-- No alarm at step `k + 1` implies none at step `k`. -/
lemma runTileFreeM_noAlarm_prev (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T) (k : ℕ)
    (h : (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω).spatialAlarm = false) :
    (runTileFreeM T st0 mass0 σ₀ A_pass k ω).spatialAlarm = false := by
  cases ha : (runTileFreeM T st0 mass0 σ₀ A_pass k ω).spatialAlarm
  · rfl
  · have hs := (runTileFreeM_stopped T st0 mass0 σ₀ A_pass ω k).trans ha
    change (stepTileExec T A_pass ω (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).spatialAlarm = false at h
    rw [stepTileExec_stopped_true T A_pass ω _ hs] at h
    exact ha.symm.trans h

/-- **Exact description of the trial**: without spatial alarm the invariant holds at every step. -/
theorem runTileFreeM_inv (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T) (k : ℕ)
    (hk : k ≤ T.numSlots) (hal : (runTileFreeM T st0 mass0 σ₀ A_pass k ω).spatialAlarm = false) :
    StInv T σ₀ ω (preSiteM T st0 mass0) (preMass st0 mass0)
      (runTileFreeM T st0 mass0 σ₀ A_pass k ω) := by
  induction k with
  | zero =>
    refine ⟨⟨fun _ h => h, T.hslots_nodup, fun _ _ _ => rfl, fun _ _ => rfl,
      fun v hv hr _ => absurd hv hr, fun _ _ => rfl, fun v => ?_,
      fun z r hz => absurd hz (Finset.notMem_empty _)⟩, rfl⟩
    have hm : (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω).portMass v = preMass st0 mass0 v :=
      initM_portMass T st0 mass0 σ₀ v
    rw [hm]
    exact .keep fun h => Or.inl h
  | succ k ih =>
    have ha := runTileFreeM_noAlarm_prev T st0 mass0 σ₀ A_pass ω k hal
    exact stInv_step T σ₀ ω _ _ A_pass (fun v hv h => preSiteM_slot v hv h) _ (ih (by omega) ha)
      (lt_of_eq_of_lt (runTileFreeM_stepIdx T st0 mass0 σ₀ A_pass ω k) hk)
      ((runTileFreeM_stopped T st0 mass0 σ₀ A_pass ω k).trans ha) hal

/-- An all-auxiliary trial never raises a spatial alarm. -/
theorem runTileFreeM_allAux_noAlarm (T : TileConfig P H s l) (hall : T.allAux = true)
    (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ)
    (ω : TileOmega P H T) (k : ℕ) :
    (runTileFreeM T st0 mass0 σ₀ A_pass k ω).spatialAlarm = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine Eq.trans ?_ ih
    change (stepTileExec T A_pass ω (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).spatialAlarm = _
    unfold stepTileExec
    simp only [hall, or_true, ↓reduceIte]
    split_ifs <;> rfl

/-- **End of a trial without alarm**: every slot was processed. -/
theorem runTileFreeM_end (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T)
    (hal : (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).spatialAlarm = false) :
    TileInv T σ₀ ω (preSiteM T st0 mass0) (preMass st0 mass0) []
      (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).curSt.site
      (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).portMass
      (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).savedSign
      (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).readCoords := by
  obtain ⟨hI, hlen⟩ := runTileFreeM_inv T st0 mass0 σ₀ A_pass ω _ le_rfl hal
  rw [runTileFreeM_stepIdx] at hlen
  rw [List.length_eq_zero_iff.mp (by omega : (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).remSlots.length = 0)]
    at hI
  exact hI

end

end Anderson3D.GapA.Exec
