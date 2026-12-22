import Anderson3D.GapAExec2Tile

/-!
# Part A: exact description of the whole sweep

Relative to the entering state `st0`, after `j` tiles every site is (up to its pending flag) in one
of five situations (`SwSite`): terminal at entry and unchanged; not yet visited, mass `1`; updated
once as a coupled site, mass `q`; converted / updated once as an auxiliary site, mass `q`, and then
pending or a recorded guard; installed with the true horizon value.

Inputs, all explicit: `SweepScheduleValid`, `TrialsCommitted` (every tile has a committed trial:
no accepted trial raised a spatial alarm, every rejected tile has a retry) and `SweepTruth` (the
seeds read the flips of the planned signs, and the saved-sign rule recovers the planned sign).

* `sweepRunM_mass_q`: every surviving site ends at mass `q`.
* `sweepEndM_aux_pending`: every auxiliary survivor is pending at the sweep end.
* `stepSite_tileStepM`: the per-step relation used for `SweepOutcome` and `SweepOutcomeK`.
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. Pending flags and signs -/

/-- Replace the pending flag. -/
def withP (sd : SiteData) (p : Bool) : SiteData := { sd with pending := p }

lemma withP_self (sd : SiteData) : withP sd sd.pending = sd := rfl

lemma preconvertSite_withP (t : ℝ) (sd : SiteData) (p : Bool) :
    preconvertSite t (withP sd p) = withP (preconvertSite t sd) p := by
  unfold preconvertSite withP
  dsimp only
  split_ifs <;> rfl

lemma preconvertSite_of_ne (t : ℝ) (sd : SiteData) (h : sd.kind ≠ .coupled) :
    preconvertSite t sd = sd := by
  unfold preconvertSite; rw [ite_eq_right h]

lemma decide_signVal (b : Bool) {m : ℝ} (hm : 0 < m) :
    decide (0 < Anderson3D.signVal b * m) = b := by
  cases b
  · simp only [Anderson3D.signVal, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, Left.neg_pos_iff,
      decide_eq_false_iff_not, not_lt]
    exact hm.le
  · simp only [Anderson3D.signVal, ↓reduceIte, one_mul, hm, decide_true]

lemma reportMag_pos (P : ScaleParams) (H : HorizonConfig P) {n : ℕ} (hn : 1 ≤ n) :
    0 < Replay.reportMag P.σ P.q H.m n := by
  unfold Replay.reportMag
  refine Real.sqrt_pos.mpr (mul_pos (Replay.lambdaSq_pos P.hσ0 P.hq0 P.hq_lt1 H.hm_pos) ?_)
  have := pow_lt_one₀ P.hq0.le P.hq_lt1 (by omega : n ≠ 0)
  linarith

/-! ## 2. Inputs -/

variable {Ω : Type} {s : ℕ}

/-- **Every tile has a committed trial.** -/
structure TrialsCommitted (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
    (st0 : GlobalStageState H.L) : Prop where
  /-- An accepted first trial raised no spatial alarm (`TileSound.accept_outer`, `no_alarm`). -/
  no_alarm : ∀ j (hj : j < sch.order.length), (d sch.order[j]).accept = true →
    (mainEndM sch ω (prefixAccM sch ω d st0 j) sch.order[j]).spatialAlarm = false
  /-- A rejected tile has a committed all-auxiliary retry. -/
  retry : ∀ k, (d k).accept = false → (d k).retry ≠ none

/-- **Signs.** `τ`, `τ'` are the planned signs at stages `s`, `s + 1` and `η` the horizon signs. -/
structure SweepTruth (sch : SweepSchedule P H Ω s) (ω : Ω) (st0 : GlobalStageState H.L)
    (τ τ' η : Torus3D H.L → Bool) : Prop where
  /-- Saved-sign rule of the schedule. -/
  sign_rule : ∀ st v, sch.signOf st v = decide (0 < (st.site v).a)
  /-- The tile seed reads the next planned flip. -/
  next : ∀ k, ∀ v ∈ (sch.cfg k).U_phys,
    omegaNextFlip (sch.cfg k) (sch.seed k ω) v = xor (τ v) (τ' v)
  /-- The tile seed reads the planned flips to the horizon. -/
  final : ∀ k, ∀ v ∈ (sch.cfg k).U_phys, ∀ f : Torus3D H.L → Bool,
    omegaFinalSign (sch.cfg k) f (sch.seed k ω) v = xor (f v) (xor (τ v) (η v))
  /-- Entering coupled sites carry the planned sign. -/
  entry : ∀ v, (st0.site v).kind = .coupled → decide (0 < (st0.site v).a) = τ v
  /-- Entering auxiliary sites are pending. -/
  entry_aux : ∀ v, (st0.site v).kind = .auxiliary → (st0.site v).pending = true
  /-- Late regime: a coupled site converted and updated in this stage still shows its sign. -/
  prov : H.lam > (H.clock s) ^ Freedman.aPar → 1 ≤ s → ∀ v, (st0.site v).kind = .coupled → ∀ ξ,
    decide (0 < (auxUpd P (H.clock s) (preconvertSite (H.clock s) (st0.site v)) ξ).a) = τ v

lemma isLate_iff {l : ℕ} (T : TileConfig P H s l) :
    T.isLate = true ↔ H.lam > (H.clock s) ^ Freedman.aPar := by
  unfold TileConfig.isLate TileConfig.t; exact decide_eq_true_iff

/-! ## 3. Per-site relations -/

/-- Situation of the site `v` during the sweep.  `todo`: no processed tile has the slot `v`. -/
inductive SwSite (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) (e : SiteData) (b b' h : Bool)
    (guard todo : Prop) : SiteData → ℝ → Prop
  | old (hk : e.kind = .terminal) (m : ℝ) : SwSite P H s e b b' h guard todo e m
  | fresh (hk : e.kind ≠ .terminal) (ht : todo) (p : Bool) (hp : e.pending = true → p = true) :
      SwSite P H s e b b' h guard todo (withP e p) 1
  | coup (hk : e.kind = .coupled) (ht : ¬ todo) (p : Bool)
      (hl : H.lam > (H.clock s) ^ Freedman.aPar → 1 ≤ s → b = b') :
      SwSite P H s e b b' h guard todo (withP (coupUpd P H s e b (xor b b')) p) P.q
  | aux (hk : e.kind ≠ .terminal) (ht : ¬ todo) (ξ p : Bool) (hp : p = true ∨ (guard ∧ e.kind = .coupled)) :
      SwSite P H s e b b' h guard todo
        (withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ) p) P.q
  | term (hk : e.kind ≠ .terminal) (sd : SiteData) (h1 : sd.kind = .terminal)
      (h3 : sd.a = P.σ * Anderson3D.signVal h) (m : ℝ) : SwSite P H s e b b' h guard todo sd m

/-- One committed tile step at the site `v`, relative to the entering data `e` of the stage. -/
inductive StepSite (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) (e : SiteData) (b b' h : Bool)
    (cur : SiteData) : SiteData → Prop
  | flag (p : Bool) (hp : cur.pending = true → p = true) (hk : cur.kind = .terminal → p = cur.pending) :
      StepSite P H s e b b' h cur (withP cur p)
  | coup (hk : e.kind = .coupled) (p₀ p : Bool) (h0 : cur = withP e p₀) :
      StepSite P H s e b b' h cur (withP (coupUpd P H s e b (xor b b')) p)
  | aux (hk : e.kind ≠ .terminal) (p₀ : Bool) (h0 : cur = withP e p₀) (ξ p : Bool) :
      StepSite P H s e b b' h cur (withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ) p)
  | term (hk : cur.kind ≠ .terminal) (sd : SiteData) (h1 : sd.kind = .terminal)
      (h3 : sd.a = P.σ * Anderson3D.signVal h) : StepSite P H s e b b' h cur sd

section SiteLemmas

variable {e : SiteData} {b b' h : Bool} {guard todo guard' todo' : Prop} {sd : SiteData} {m : ℝ}

lemma auxUpd_kind {t : ℝ} {sd : SiteData} {ξ : Bool} (h : sd.kind ≠ .terminal) :
    (auxUpd P t (preconvertSite t sd) ξ).kind = .auxiliary := by
  change (preconvertSite t sd).kind = .auxiliary
  cases hk : (preconvertSite t sd).kind with
  | auxiliary => rfl
  | coupled => exact absurd hk (preconvertSite_ne_coupled _ _)
  | terminal => exact absurd ((preconvertSite_kind_terminal_iff _ _).1 hk) h

lemma SwSite.e_nonterm (hS : SwSite P H s e b b' h guard todo sd m) (hk : sd.kind ≠ .terminal) :
    e.kind ≠ .terminal := by
  cases hS with
  | old hk' m => exact hk
  | fresh hk' ht p hp => exact hk'
  | coup hk' ht p hl => rw [hk']; exact fun h => by cases h
  | aux hk' ht ξ p hp => exact hk'
  | term hk' sd h1 h3 m => exact hk'

/-- An unvisited surviving site. -/
lemma SwSite.fresh_of (hS : SwSite P H s e b b' h guard todo sd m) (ht : todo)
    (hk : sd.kind ≠ .terminal) :
    ∃ p, sd = withP e p ∧ (e.pending = true → p = true) ∧ m = 1 := by
  cases hS with
  | old hk' m => exact absurd hk' hk
  | fresh hk' ht p hp => exact ⟨p, rfl, hp, rfl⟩
  | coup hk' ht' p hl => exact absurd ht ht'
  | aux hk' ht' ξ p hp => exact absurd ht ht'
  | term hk' sd h1 h3 m => exact absurd h1 hk

/-- A visited surviving site has mass `q`. -/
lemma SwSite.mass_q (hS : SwSite P H s e b b' h guard todo sd m) (ht : ¬ todo)
    (hk : sd.kind ≠ .terminal) : m = P.q := by
  cases hS with
  | old hk' m => exact absurd hk' hk
  | fresh hk' ht' p hp => exact absurd ht' ht
  | coup hk' ht' p hl => rfl
  | aux hk' ht' ξ p hp => rfl
  | term hk' sd h1 h3 m => exact absurd h1 hk

lemma SwSite.mass_cases (hS : SwSite P H s e b b' h guard todo sd m) (hk : sd.kind ≠ .terminal) :
    (todo ∧ m = 1) ∨ (¬ todo ∧ m = P.q) := by
  by_cases ht : todo
  · obtain ⟨p, _, _, hm⟩ := hS.fresh_of ht hk; exact Or.inl ⟨ht, hm⟩
  · exact Or.inr ⟨ht, hS.mass_q ht hk⟩

/-- Unchanged site (possibly a different mass if terminal), weaker side conditions. -/
lemma SwSite.keep (hS : SwSite P H s e b b' h guard todo sd m) (hg : guard → guard')
    (ht : sd.kind ≠ .terminal → (todo ↔ todo')) {m' : ℝ} (hm : sd.kind ≠ .terminal → m' = m) :
    SwSite P H s e b b' h guard' todo' sd m' := by
  by_cases hk : sd.kind = .terminal
  · cases hS with
    | old hk' m => exact .old hk' _
    | fresh hk' ht' p hp => exact absurd hk hk'
    | coup hk' ht' p hl => exact absurd hk (by change e.kind ≠ _; rw [hk']; exact fun h => by cases h)
    | aux hk' ht' ξ p hp =>
      have : (withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ) p).kind = .auxiliary :=
        auxUpd_kind (P := P) (ξ := ξ) hk'
      rw [this] at hk; cases hk
    | term hk' sd h1 h3 m => exact .term hk' _ h1 h3 _
  · rw [hm hk]
    have ht' := ht hk
    cases hS with
    | old hk' m => exact absurd hk' hk
    | fresh hk' ht1 p hp => exact .fresh hk' (ht'.1 ht1) p hp
    | coup hk' ht1 p hl => exact .coup hk' (fun h => ht1 (ht'.2 h)) p hl
    | aux hk' ht1 ξ p hp => exact .aux hk' (fun h => ht1 (ht'.2 h)) ξ p (hp.imp_right fun h => ⟨hg h.1, h.2⟩)
    | term hk' sd h1 h3 m => exact absurd h1 hk

/-- Setting the pending flag of a surviving site. -/
lemma SwSite.mark (hS : SwSite P H s e b b' h guard todo sd m) (hk : sd.kind ≠ .terminal) :
    SwSite P H s e b b' h guard todo (withP sd true) m := by
  cases hS with
  | old hk' m => exact absurd hk' hk
  | fresh hk' ht1 p hp => exact .fresh hk' ht1 true fun _ => rfl
  | coup hk' ht1 p hl => exact .coup hk' ht1 true hl
  | aux hk' ht1 ξ p hp => exact .aux hk' ht1 ξ true (Or.inl rfl)
  | term hk' sd h1 h3 m => exact absurd h1 hk

/-- A step from the marked site is a step from the site. -/
lemma StepSite.of_mark {new : SiteData} (hk : sd.kind ≠ .terminal)
    (hS : StepSite P H s e b b' h (withP sd true) new) : StepSite P H s e b b' h sd new := by
  cases hS with
  | flag p hp hk' => exact .flag p (fun _ => hp rfl) (fun h => absurd h hk)
  | coup hk' p₀ p h0 =>
    refine .coup hk' sd.pending p ?_
    have := congrArg (fun z => withP z sd.pending) h0
    exact this
  | aux hk' p₀ h0 ξ p =>
    refine .aux hk' sd.pending ?_ ξ p
    have := congrArg (fun z => withP z sd.pending) h0
    exact this
  | term hk' sd' h1 h3 => exact .term hk _ h1 h3

/-- **Saved sign of a surviving non-pending site in the late regime.** -/
lemma SwSite.sign (hS : SwSite P H s e b b' h guard todo sd m) (hk : sd.kind ≠ .terminal)
    (hp : sd.pending = false) (hlate : H.lam > (H.clock s) ^ Freedman.aPar) (hs1 : 1 ≤ s)
    (h_entry : e.kind = .coupled → decide (0 < e.a) = b)
    (h_aux : e.kind = .auxiliary → e.pending = true)
    (h_prov : e.kind = .coupled → ∀ ξ,
      decide (0 < (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ).a) = b) :
    decide (0 < sd.a) = b := by
  have hcase : e.kind ≠ .terminal → e.kind = .coupled ∨ e.kind = .auxiliary := by
    intro h'; cases hke : e.kind with
    | coupled => exact Or.inl rfl
    | auxiliary => exact Or.inr rfl
    | terminal => exact absurd hke h'
  cases hS with
  | old hk' m => exact absurd hk' hk
  | fresh hk' ht1 p hp' =>
    rcases hcase hk' with h' | h'
    · exact h_entry h'
    · have h2 : p = true := hp' (h_aux h')
      have h3 : p = false := hp
      rw [h2] at h3; cases h3
  | coup hk' ht1 p hl =>
    have hb := hl hlate hs1
    change decide (0 < Anderson3D.signVal (xor b (xor b b')) * Replay.reportMag P.σ P.q H.m (s + 1)) = b
    rw [decide_signVal _ (reportMag_pos P H (by omega)), ← hb]
    cases b <;> rfl
  | aux hk' ht1 ξ p hp' =>
    rcases hp' with h2 | h2
    · have h3 : p = false := hp
      rw [h2] at h3; cases h3
    · exact h_prov h2.2 ξ
  | term hk' sd h1 h3 m => exact absurd h1 hk

end SiteLemmas

/-! ## 4. One tile -/

/-- **One trial at one site.**  `T` is the configuration of the trial, `ω'` its sample, `stA`, `mass`
its entering state and masses; `todo'` is `todo` after the tile. -/
theorem tile_site {l : ℕ} (T : TileConfig P H s l) (ω' : TileOmega P H T) (σ₀ : Torus3D H.L → Bool)
    (stA : GlobalStageState H.L) (mass : Torus3D H.L → ℝ) (v : Torus3D H.L) {e new : SiteData}
    {b b' h : Bool} {guard guard' todo todo' : Prop} {m' : ℝ}
    (hσ : σ₀ v = decide (0 < (stA.site v).a))
    (hnext : T.allAux = false → v ∈ T.U_phys → omegaNextFlip T ω' v = xor b b')
    (hfinal : T.allAux = false → v ∈ T.U_phys → omegaFinalSign T σ₀ ω' v = xor (σ₀ v) (xor b h))
    (h_entry : e.kind = .coupled → decide (0 < e.a) = b)
    (h_aux : e.kind = .auxiliary → e.pending = true)
    (h_prov : H.lam > (H.clock s) ^ Freedman.aPar → 1 ≤ s → e.kind = .coupled → ∀ ξ,
      decide (0 < (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ).a) = b)
    (hS : SwSite P H s e b b' h guard todo (stA.site v) (mass v))
    (hR : SiteRes T σ₀ ω' [] (preSiteM T stA mass v) (preMass stA mass v) v new m')
    (hslot : v ∈ T.slotList → todo ∧ ¬ todo') (hnslot : v ∉ T.slotList → (todo ↔ todo'))
    (hg : guard → guard')
    (hconv : v ∈ T.preconvSet stA → (stA.site v).pending = true ∨ guard')
    (hallnew : T.allAux = true → new.kind = .terminal → (stA.site v).kind = .terminal) :
    StepSite P H s e b b' h (stA.site v) new ∧ SwSite P H s e b b' h guard' todo' new m' := by
  have hUslot : v ∈ T.slotList → v ∈ T.U_phys := fun hv =>
    T.hK0_sub_U (T.hslots_sub_K0 (List.mem_toFinset.mpr hv))
  have hconvslot : v ∈ T.preconvSet stA → v ∈ T.slotList := fun hv => by
    unfold TileConfig.preconvSet at hv
    split_ifs at hv <;> exact List.mem_toFinset.mp (Finset.mem_inter.mp hv).1
  have hpreterm := preSiteM_terminal T stA mass v
  generalize hpre : preSiteM T stA mass v = pre at hR
  rw [hpre] at hpreterm
  cases hR with
  | keep hk =>
    have hnc : v ∉ T.preconvSet stA := fun hc => by
      have h1 := (hk (hconvslot hc)).resolve_left (by simp)
      have h2 := preconvSet_subset_active T stA hc
      simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      exact h2 (hpreterm.1 h1)
    have hpe : new = stA.site v := by rw [← hpre]; unfold preSiteM; rw [ite_eq_right hnc]
    rw [hpe]
    refine ⟨.flag _ id (fun _ => rfl), hS.keep hg (fun hnt => ?_) (fun hnt => ?_)⟩
    · refine hnslot fun hv => ?_
      exact hnt (hpreterm.1 ((hk hv).resolve_left (by simp)))
    · unfold preMass
      rw [ite_eq_left (by simpa [GlobalStageState.activeSet] using hnt)]
  | coup hs hr hk hrev =>
    obtain ⟨_, hpe⟩ := preSiteM_coupled (hpre ▸ hk)
    obtain ⟨hall, _⟩ := preSiteM_slot v hs (hpre ▸ hk)
    rw [hpre] at hpe
    rw [hpe] at hk
    obtain ⟨ht, ht'⟩ := hslot hs
    obtain ⟨p, hcur, hp, _⟩ := hS.fresh_of ht (by rw [hk]; exact fun h => by cases h)
    have hke : e.kind = .coupled := by rw [hcur] at hk; exact hk
    have hsig : σ₀ v = b := by rw [hσ, hcur]; exact h_entry hke
    have hfl := hnext hall (hUslot hs)
    rw [hpe, hsig, hfl, hcur]
    refine ⟨.coup hke p p rfl, .coup hke ht' p fun hl h1 => ?_⟩
    have hf : omegaNextFlip T ω' v = false := by
      cases hf : omegaNextFlip T ω' v
      · rfl
      · exact absurd ⟨(isLate_iff T).2 hl, h1, hf⟩ hrev
    rw [hf] at hfl
    exact (by decide : ∀ x y : Bool, false = xor x y → x = y) b b' hfl
  | aux hs hr hk ξ =>
    obtain ⟨ht, ht'⟩ := hslot hs
    have hnt : (stA.site v).kind ≠ .terminal := fun h' => by
      rw [hpreterm.2 h'] at hk; cases hk
    obtain ⟨p, hcur, hp, hm⟩ := hS.fresh_of ht hnt
    have hke : e.kind ≠ .terminal := by rw [hcur] at hnt; exact hnt
    have hpe : pre = withP (preconvertSite (H.clock s) e) p := by
      rw [← hpre]; unfold preSiteM
      split_ifs with hc
      · rw [hm, one_mul, hcur, preconvertSite_withP]; rfl
      · rw [hcur, preconvertSite_of_ne]
        intro hec
        rw [← hpre] at hk
        unfold preSiteM at hk
        rw [ite_eq_right hc, hcur] at hk
        have : e.kind = .auxiliary := hk
        rw [this] at hec; cases hec
    rw [hpe]
    refine ⟨.aux hke p hcur ξ p, .aux hke ht' ξ p ?_⟩
    cases hkk : e.kind with
    | terminal => exact absurd hkk hke
    | auxiliary => exact Or.inl (hp (h_aux hkk))
    | coupled =>
      have hc : v ∈ T.preconvSet stA := by
        by_contra hc
        rw [← hpre] at hk
        unfold preSiteM at hk
        rw [ite_eq_right hc, hcur] at hk
        have : e.kind = .auxiliary := hk
        rw [this] at hkk; cases hkk
      rcases hconv hc with h' | h'
      · rw [hcur] at h'; exact Or.inl h'
      · exact Or.inr ⟨h', rfl⟩
  | term x hx hrev hd hk hpend sd h1 h2 h3 =>
    have hnt : (stA.site v).kind ≠ .terminal := fun h' => hk (hpreterm.2 h')
    have hall : T.allAux = false := by
      cases ha : T.allAux
      · rfl
      · exact absurd (hallnew ha h1) hnt
    have hpA : (stA.site v).pending = false := by
      rw [← preSiteM_pending T stA mass v, hpre]; exact hpend
    have hU : v ∈ T.U_phys := (T.hU_cascade_closed x (List.mem_toFinset.mpr hx) v hd).1
    have hl := (isLate_iff T).1 hrev.1
    have hsig : σ₀ v = b := by
      rw [hσ]
      exact hS.sign hnt hpA hl hrev.2.1 h_entry h_aux (h_prov hl hrev.2.1)
    have ha : new.a = P.σ * Anderson3D.signVal h := by
      rw [h3, hfinal hall hU, hsig]
      cases b <;> cases h <;> rfl
    exact ⟨.term hnt _ h1 ha, .term (hS.e_nonterm hnt) _ h1 ha _⟩

/-! ## 5. The sweep -/

section Sweep

variable (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
  (st0 : GlobalStageState H.L) (τ τ' η : Torus3D H.L → Bool)

/-- `v` is not a slot of the first `j` tiles. -/
def TodoAt (j : ℕ) (v : Torus3D H.L) : Prop :=
  ∀ i (hi : i < sch.order.length), i < j → v ∉ (sch.cfg sch.order[i]).Q_tile

/-- The site invariant of the sweep. -/
def SwInv (j : ℕ) (acc : SweepAccM H.L sch.nT) : Prop :=
  ∀ v, SwSite P H s (st0.site v) (τ v) (τ' v) (η v) (v ∈ acc.guards) (TodoAt sch j v)
    (acc.st.site v) (acc.mass v)

variable {sch} in
lemma todoAt_slot (hV : SweepScheduleValid sch) {j : ℕ} (hj : j < sch.order.length) {v : Torus3D H.L}
    (hv : v ∈ (sch.cfg sch.order[j]).Q_tile) : TodoAt sch j v ∧ ¬ TodoAt sch (j + 1) v := by
  refine ⟨fun i hi hij hvi => ?_, fun h => h j hj (by omega) hv⟩
  have hne : sch.order[i] ≠ sch.order[j] := fun h' =>
    absurd ((hV.order_nodup.getElem_inj_iff (hi := hi) (hj := hj)).1 h') (by omega)
  exact Finset.disjoint_left.mp (hV.slots_disj _ _ hne) hvi hv

variable {sch} in
lemma todoAt_other {j : ℕ} (hj : j < sch.order.length) {v : Torus3D H.L}
    (hv : v ∉ (sch.cfg sch.order[j]).Q_tile) : TodoAt sch j v ↔ TodoAt sch (j + 1) v := by
  refine ⟨fun h i hi hij => ?_, fun h i hi hij => h i hi (by omega)⟩
  by_cases he : i = j
  · subst he; exact hv
  · exact h i hi (by omega)

/-- **One tile step**: the per-site step relation and the invariant after the step. -/
theorem swInv_tileStepM (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (acc : SweepAccM H.L sch.nT) (j : ℕ) (hj : j < sch.order.length)
    (hI : SwInv sch st0 τ τ' η j acc) (dk : TileDecision sch sch.order[j])
    (hal : dk.accept = true → (mainEndM sch ω acc sch.order[j]).spatialAlarm = false)
    (hre : dk.accept = false → dk.retry ≠ none) :
    (∀ v, StepSite P H s (st0.site v) (τ v) (τ' v) (η v) (acc.st.site v)
        ((tileStepM sch ω acc sch.order[j] dk).st.site v)) ∧
      SwInv sch st0 τ τ' η (j + 1) (tileStepM sch ω acc sch.order[j] dk) := by
  suffices h : ∀ v, StepSite P H s (st0.site v) (τ v) (τ' v) (η v) (acc.st.site v)
        ((tileStepM sch ω acc sch.order[j] dk).st.site v) ∧
      SwSite P H s (st0.site v) (τ v) (τ' v) (η v)
        (v ∈ (tileStepM sch ω acc sch.order[j] dk).guards) (TodoAt sch (j + 1) v)
        ((tileStepM sch ω acc sch.order[j] dk).st.site v)
        ((tileStepM sch ω acc sch.order[j] dk).mass v) from ⟨fun v => (h v).1, fun v => (h v).2⟩
  intro v
  cases ha : dk.accept
  · cases hr : dk.retry with
    | none => exact absurd hr (hre ha)
    | some ω' =>
      rw [tileStepM_retry sch ω acc _ dk ha ω' hr]
      dsimp only
      have hQ := hV.retry_slots sch.order[j]
      have hslotiff : v ∈ (sch.retryCfg sch.order[j]).slotList ↔ v ∈ (sch.cfg sch.order[j]).Q_tile := by
        rw [← hQ]; exact List.mem_toFinset.symm
      have hend := runTileFreeM_end (sch.retryCfg sch.order[j]) (rollbackM sch acc sch.order[j]) acc.mass
        (sch.signOf (rollbackM sch acc sch.order[j])) sch.A_pass ω'
        (runTileFreeM_allAux_noAlarm _ (sch.hretry_aux _) _ _ _ _ _ _)
      have hKP := kindPendOK_runTileFreeM (sch.retryCfg sch.order[j]) (rollbackM sch acc sch.order[j])
        acc.mass (sch.signOf (rollbackM sch acc sch.order[j])) sch.A_pass
        (sch.retryCfg sch.order[j]).numSlots ω'
      have hroll : ((rollbackM sch acc sch.order[j]).site v = acc.st.site v ∧
            ((acc.st.site v).kind = .terminal ∨ v ∉ (sch.cfg sch.order[j]).Q_test)) ∨
          ((rollbackM sch acc sch.order[j]).site v = withP (acc.st.site v) true ∧
            (acc.st.site v).kind ≠ .terminal) := by
        unfold rollbackM markPending hardAddM
        dsimp only
        split_ifs with h'
        · exact Or.inr ⟨rfl, h'.2⟩
        · refine Or.inl ⟨rfl, ?_⟩
          by_cases hk : (acc.st.site v).kind = .terminal
          · exact Or.inl hk
          · refine Or.inr fun hq => h' ⟨Finset.mem_inter.mpr ⟨hq, ?_⟩, hk⟩
            simpa [GlobalStageState.activeSet] using hk
      have hSr : SwSite P H s (st0.site v) (τ v) (τ' v) (η v) (v ∈ acc.guards) (TodoAt sch j v)
          ((rollbackM sch acc sch.order[j]).site v) (acc.mass v) := by
        rcases hroll with ⟨h', _⟩ | ⟨h', hk⟩
        · rw [h']; exact hI v
        · rw [h']; exact (hI v).mark hk
      have hmain := tile_site (sch.retryCfg sch.order[j]) ω' _ (rollbackM sch acc sch.order[j]) acc.mass v
        (e := st0.site v) (b := τ v) (b' := τ' v) (h := η v) (guard := v ∈ acc.guards)
        (guard' := v ∈ acc.guards) (todo := TodoAt sch j v) (todo' := TodoAt sch (j + 1) v)
        (hT.sign_rule _ v)
        (fun h' => absurd h' (by rw [sch.hretry_aux]; exact fun h => by cases h))
        (fun h' => absurd h' (by rw [sch.hretry_aux]; exact fun h => by cases h))
        (hT.entry v) (hT.entry_aux v) (fun hl h1 hk => hT.prov hl h1 v hk) hSr (hend.site v)
        (fun hv => todoAt_slot hV hj (hslotiff.1 hv)) (fun hv => todoAt_other hj (fun h' => hv (hslotiff.2 h')))
        id (fun hc => ?_) (fun _ hk => ?_)
      · refine ⟨?_, hmain.2⟩
        rcases hroll with ⟨h', _⟩ | ⟨h', hk⟩
        · rw [← h']; exact hmain.1
        · exact .of_mark hk (h' ▸ hmain.1)
      · left
        have hact := preconvSet_subset_active _ _ hc
        simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hact
        have hvQ : v ∈ (sch.cfg sch.order[j]).Q_test := by
          refine hV.retry_sub_test _ ?_
          unfold TileConfig.preconvSet at hc
          split_ifs at hc <;> exact (Finset.mem_inter.mp hc).1
        rcases hroll with ⟨h', hk | hk⟩ | ⟨h', hk⟩
        · rw [h'] at hact; exact absurd hk hact
        · exact absurd hvQ hk
        · rw [h']; rfl
      · exact ((hKP v).2.2 hk).resolve_right (not_installWit_of_allAux _ (sch.hretry_aux _) ω' v)
  · rw [tileStepM_accept sch ω acc _ dk ha]
    dsimp only
    have hend := runTileFreeM_end (sch.cfg sch.order[j]) acc.st acc.mass (sch.signOf acc.st) sch.A_pass
      (sch.seed sch.order[j] ω) (hal ha)
    exact tile_site (sch.cfg sch.order[j]) (sch.seed sch.order[j] ω) _ acc.st acc.mass v
      (hT.sign_rule _ v) (fun _ hU => hT.next _ v hU) (fun _ hU => hT.final _ v hU _)
      (hT.entry v) (hT.entry_aux v) (fun hl h1 hk => hT.prov hl h1 v hk) (hI v) (hend.site v)
      (fun hv => todoAt_slot hV hj (List.mem_toFinset.mpr hv))
      (fun hv => todoAt_other hj (fun h' => hv (List.mem_toFinset.mp h')))
      (fun h' => Finset.mem_union_left _ h') (fun hc => Or.inr (Finset.mem_union_right _ hc))
      (fun h' => absurd h' (by rw [sch.hmain_ord]; exact fun h => by cases h))

/-- **The site invariant holds before every tile and at the end.** -/
theorem swInv_prefixAccM (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (hC : TrialsCommitted sch ω d st0) (j : ℕ) (hj : j ≤ sch.order.length) :
    SwInv sch st0 τ τ' η j (prefixAccM sch ω d st0 j) := by
  refine prefixAccM_induction sch ω d st0 (SwInv sch st0 τ τ' η) (fun v => ?_)
    (fun j hj ih => (swInv_tileStepM sch ω st0 τ τ' η hV hT _ j hj ih _ (hC.no_alarm j hj)
      (hC.retry _)).2) j hj
  change SwSite P H s (st0.site v) (τ v) (τ' v) (η v) _ _ (st0.site v) 1
  by_cases hk : (st0.site v).kind = .terminal
  · exact .old hk 1
  · exact .fresh hk (fun i _ hi => absurd hi (by omega)) (st0.site v).pending id

/-- **The step relation of every tile of the sweep.** -/
theorem stepSite_prefixAccM (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (hC : TrialsCommitted sch ω d st0) (j : ℕ) (hj : j < sch.order.length) (v : Torus3D H.L) :
    StepSite P H s (st0.site v) (τ v) (τ' v) (η v) ((prefixAccM sch ω d st0 j).st.site v)
      ((prefixAccM sch ω d st0 (j + 1)).st.site v) := by
  rw [prefixAccM_succ sch ω d st0 j hj]
  exact (swInv_tileStepM sch ω st0 τ τ' η hV hT _ j hj
    (swInv_prefixAccM sch ω d st0 τ τ' η hV hT hC j hj.le) _ (hC.no_alarm j hj) (hC.retry _)).1 v

variable {sch} in
lemma not_todoAt_end (hV : SweepScheduleValid sch) (v : Torus3D H.L) :
    ¬ TodoAt sch sch.order.length v := by
  intro h
  obtain ⟨k, hk⟩ := hV.slots_cover v
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hV.order_mem k)
  exact h i hi hi hk

/-- **Every surviving site ends the sweep at mass `q`.** -/
theorem sweepRunM_mass_q (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (hC : TrialsCommitted sch ω d st0) :
    ∀ i ∈ (sweepRunM sch ω d st0).st.activeSet, (sweepRunM sch ω d st0).mass i = P.q := by
  intro i hi
  have h := swInv_prefixAccM sch ω d st0 τ τ' η hV hT hC _ le_rfl i
  rw [prefixAccM_length] at h
  exact h.mass_q (not_todoAt_end hV i) (by simpa [GlobalStageState.activeSet] using hi)

/-- During the sweep every surviving site has mass `1` (not yet visited) or `q` (visited). -/
theorem prefixAccM_mass (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (hC : TrialsCommitted sch ω d st0) (j : ℕ) (hj : j ≤ sch.order.length) :
    ∀ i ∈ (prefixAccM sch ω d st0 j).st.activeSet,
      (TodoAt sch j i ∧ (prefixAccM sch ω d st0 j).mass i = 1) ∨
        (¬ TodoAt sch j i ∧ (prefixAccM sch ω d st0 j).mass i = P.q) := fun i hi =>
  (swInv_prefixAccM sch ω d st0 τ τ' η hV hT hC j hj i).mass_cases
    (by simpa [GlobalStageState.activeSet] using hi)

/-- **Every auxiliary survivor is pending at the sweep end** (at every stage). -/
theorem sweepEndM_aux_pending (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (hC : TrialsCommitted sch ω d st0) (i : Torus3D H.L)
    (hi : ((sweepEndM sch ω d st0).site i).kind = .auxiliary) :
    ((sweepEndM sch ω d st0).site i).pending = true := by
  have h := swInv_prefixAccM sch ω d st0 τ τ' η hV hT hC _ le_rfl i
  rw [prefixAccM_length] at h
  rw [sweepEndM_site_kind] at hi
  change ((markPending (sweepRunM sch ω d st0).st (sweepRunM sch ω d st0).guards).site i).pending = true
  unfold markPending
  dsimp only
  split_ifs with hg
  · rfl
  · have hng : i ∉ (sweepRunM sch ω d st0).guards := fun h' => hg ⟨h', by rw [hi]; exact fun h => by cases h⟩
    generalize (sweepRunM sch ω d st0).st.site i = sd at h hi
    generalize (sweepRunM sch ω d st0).mass i = m at h
    cases h with
    | old hk m => exact hT.entry_aux i hi
    | fresh hk ht p hp => exact absurd ht (not_todoAt_end hV i)
    | coup hk ht p hl => exact absurd hi (by change (st0.site i).kind ≠ _; rw [hk]; exact fun h => by cases h)
    | aux hk ht ξ p hp => exact hp.resolve_right fun h' => hng h'.1
    | term hk sd h1 h3 m => rw [h1] at hi; cases hi

end Sweep

end

end Anderson3D.GapA.Exec
