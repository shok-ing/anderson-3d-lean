import Anderson3D.PrefixCommitRun
import Anderson3D.PrefixStageGap
import Anderson3D.PrefixStageRun

/-!
# The tiles of a sweep of the finished run

The inputs `RunIn` of a sweep hold for the family of horizons: clocks and parameters (`clockOn_run`, `cutOn_run`), samples
(`seedOn_run`), entering data off the cuts (`Mem.entries`), gap (`Approach.gap`). Hence

* `sweepAt_of_rule` : **the law of one trial (`TrialRule`) gives the law of the sweep** at every stage, `SweepAt`;
* `sweepInput_of_rule` : in the form `SweepInput`; no threshold for the clocks is needed.
-/

namespace Anderson3D.PrefixCommit

open Filter Topology Set Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.Multiscale Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixRule
open Anderson3D.AugSweep Anderson3D.GapTrans Anderson3D.VarStep Anderson3D.PrefixStage Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.Stage0Discharge Anderson3D.FullAssemblyRepaired3 Anderson3D.GapAProb
open AndersonTools

noncomputable section

/-! ## 1. Samples of a tile -/

section Flip

variable {P : ScaleParams} {H : HorizonConfig P} {PC : Type} [Fintype PC] [DecidableEq PC] {PV : PC → Type} [∀ c, Fintype (PV c)]
  [∀ c, DecidableEq (PV c)] {Pp : Replay.FiniteProductSpace PC PV}

/-- The flips of a site in the sample of a tile at stage `s` are the entries `s, s+1, …` of its sequence of signs and flips. -/
lemma flipAt_seq : ∀ {s l : ℕ} {T : TileConfig P H s l} (S : TileSeedEmbedding P H PC PV Pp T) {ω : FullOmega H.L H.m PC PV}
    (x : {x // x ∈ T.U_phys}) {g : ℕ → Bool} (_ : ω (.inl x.1) = g 0) (_ : ∀ n : Fin (H.m - 1), ω (.inr (.inl (x.1, n))) = g (n.val + 1))
    (r : Fin (H.m - s)), flipAt ((fullEmb S).pull ω) x r = g (s + r.val)
  | 0, _, _, _, _, _, _, h, _, ⟨0, _⟩ => h
  | 0, _, _, _, _, _, g, _, h, ⟨r + 1, _⟩ => (h _).trans (congrArg g (by dsimp only; omega))
  | s + 1, _, _, _, _, _, g, _, h, ⟨r, _⟩ => (h _).trans (congrArg g (by dsimp only; omega))

lemma horizonFlipXor_tail {f : ℕ → Bool} {R : ℕ} (hf : ∀ n, R ≤ n → f n = false) {k : ℕ} (hk : R ≤ k) :
    horizonFlipXor (fun r : Fin k => f r.val) = horizonFlipXor fun r : Fin R => f r.val := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [← ih]
    unfold horizonFlipXor
    rw [List.finRange_succ_last, List.foldr_append, List.foldr_map]
    simp only [List.foldr_cons, List.foldr_nil, Fin.val_last, hf k hk, Bool.false_xor, Fin.val_castSucc]

end Flip

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {D N : ℕ} {β σ t₁ : ℝ}

/-- Sign and flips of the pattern at the position `z`. -/
def patSeq (ξ : Pat) (z : Fin 3 → ℤ) (n : ℕ) : Bool := if n = 0 then decide (z ∈ ξ.1) else decide ((z, n - 1) ∈ ξ.2.1)

lemma patSeq_tail (ξ : Pat) (z : Fin 3 → ℤ) : ∃ R, ∀ n, R ≤ n → patSeq ξ z n = false := by
  refine ⟨ξ.2.1.sup (fun p => p.2) + 2, fun n hn => ?_⟩
  unfold patSeq
  rw [ite_eq_right (by omega), decide_eq_false_iff_not]
  intro h
  have h1 : n - 1 ≤ ξ.2.1.sup (fun p => p.2) := Finset.le_sup (f := fun p : (Fin 3 → ℤ) × ℕ => p.2) h
  omega

section Seed

variable {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} {qs : ℝ} {s : ℕ} {c : ShapeConst}

/-- The slot values of a tile, if the seeds at its number are known. -/
lemma seedSeq_run {x : Mem ha hab hb D N β σ t₁} {ω : x.d.Om} {n : Fin x.d.H.m} {k k' : Fin (x.d.I.grid n).nT} (hk : k = k') {M : ℕ}
    (hN : (x.d.I.cfg n k' false).numSlots = M) {F : ℕ → ℕ}
    (hω : ∀ j : Fin (x.d.I.cfg n k' false).numSlots, (ω (.inr (.inr ⟨n, k', j⟩))).val = F j.val) (A : ℝ) :
    seedSeq ((sched (privFam x.d.I) A stageSign n).seed k ω) = fun i => if i < M then F i else 0 := by
  subst hk hN
  funext i
  unfold seedSeq
  by_cases hi : i < (x.d.I.cfg n k false).numSlots
  · rw [ite_eq_left hi]
    refine (dite_eq_left hi).trans ?_
    exact (congrArg Fin.val (fullEmb_slot ((privFam x.d.I).S n k) ω ⟨i, hi⟩)).trans (hω ⟨i, hi⟩)
  · rw [ite_eq_right hi]
    exact dite_eq_right hi

/-- The slot values of the tile at `w`, from the seeds at its corner. -/
lemma slots_run {x : Mem ha hab hb D N β σ t₁} {ω : x.d.Om} {n : Fin x.d.H.m} (hn : n.val = s) {b' : ℕ} (hb' : 1 ≤ b')
    (e2 : side x.d.H s = b') {w : Fin 3 → ℤ} (e4 : ∀ a, RegAx x.d.H.L b' (w a)) (e5 : ∀ a, RegAx x.d.H.L b' (cornerOf b' 0 w a))
    {G : ℕ → ℕ} (e1 : ∀ hs : s < x.d.H.m, IsCorner (side x.d.H s) 0 (cornerOf b' 0 w) →
      ∀ j : Fin (x.d.I.cfg ⟨s, hs⟩ ((x.d.I.grid ⟨s, hs⟩).tileOf (coordChart 0 0 (cornerOf b' 0 w))) false).numSlots,
        (ω (.inr (.inr ⟨⟨s, hs⟩, (x.d.I.grid ⟨s, hs⟩).tileOf (coordChart 0 0 (cornerOf b' 0 w)), j⟩))).val =
          min (G j.val) (2 * (side x.d.H s ^ 3 - j.val) - 1)) (A : ℝ) :
    seedSeq ((sched (privFam x.d.I) A stageSign n).seed (tileK x.d.I n w) ω) = fun i =>
      if i < b' ^ 3 then min (G i) (2 * (b' ^ 3 - i) - 1) else 0 := by
  obtain ⟨n, e3⟩ := n
  have hn : n = s := hn
  subst hn e2
  have hcor : IsCorner (side x.d.H n) 0 (cornerOf (side x.d.H n) 0 w) := cornerOf_isCorner _ _ _
  have hreg : ∀ a, RegAx x.d.H.L (side x.d.H n) (cornerOf (side x.d.H n) 0 w a + (0 : Fin 3 → ℤ) a) := fun a => by
    rw [Pi.zero_apply, add_zero]; exact e5 a
  have hk : tileK x.d.I ⟨n, e3⟩ w = (x.d.I.grid ⟨n, e3⟩).tileOf (coordChart 0 0 (cornerOf (side x.d.H n) 0 w)) :=
    (tileOf_cornerOf (G := x.d.I.grid ⟨n, e3⟩) (t := 0) (t' := 0) (w := w) (fun a => by rw [sub_self]; exact dvd_zero _)
      fun a => by rw [Pi.zero_apply, add_zero]; exact e4 a).symm
  exact seedSeq_run hk (numSlots_regular x.d.I ⟨n, e3⟩ hb' hreg hcor)
    (F := fun i => min (G i) (2 * (side x.d.H n ^ 3 - i) - 1)) (fun j => e1 e3 hcor j) A

/-- The flips of a site in the sample of a tile, from signs and flips at its position. -/
lemma flips_run {x : Mem ha hab hb D N β σ t₁} {ω : x.d.Om} {ξ : Pat} {z : Fin 3 → ℤ} {y : Torus3D x.d.H.L}
    (e1 : ω (.inl y) = decide (z ∈ ξ.1)) (e2 : ∀ n : Fin (x.d.H.m - 1), ω (.inr (.inl (y, n))) = decide ((z, n.val) ∈ ξ.2.1))
    (A : ℝ) (n : Fin x.d.H.m) (k : Fin (x.d.I.grid n).nT) (hy : y ∈ (x.d.I.cfg n k false).U_phys) (r : Fin (x.d.H.m - n.val)) :
    flipAt ((sched (privFam x.d.I) A stageSign n).seed k ω) ⟨y, hy⟩ r = patSeq ξ z (n.val + r.val) :=
  flipAt_seq ((privFam x.d.I).S n k) (ω := ω) ⟨y, hy⟩ (g := patSeq ξ z) e1 e2 r

lemma next_run {x : Mem ha hab hb D N β σ t₁} {ω : x.d.Om} {ξ : Pat} {z : Fin 3 → ℤ} {y : Torus3D x.d.H.L}
    (e1 : ω (.inl y) = decide (z ∈ ξ.1)) (e2 : ∀ n : Fin (x.d.H.m - 1), ω (.inr (.inl (y, n))) = decide ((z, n.val) ∈ ξ.2.1))
    (A : ℝ) (n : Fin x.d.H.m) (k : Fin (x.d.I.grid n).nT) {q : Prop} [Decidable q] (hq : y ∈ (x.d.I.cfg n k false).U_phys ↔ q) :
    omegaNextFlip (x.d.I.cfg n k false) ((sched (privFam x.d.I) A stageSign n).seed k ω) y = if q then patSeq ξ z n.val else false := by
  by_cases hx : q
  · rw [ite_eq_left hx]
    have h3 := hq.2 hx
    exact (nextFlip_of_mem h3).trans (flips_run e1 e2 A n k h3 ⟨0, Nat.sub_pos_of_lt (x.d.I.cfg n k false).hs_lt⟩)
  · rw [ite_eq_right hx]
    exact dite_eq_right fun h => hx (hq.1 h)

lemma final_run {x : Mem ha hab hb D N β σ t₁} {ω : x.d.Om} {ξ : Pat} {z : Fin 3 → ℤ} {y : Torus3D x.d.H.L}
    (e1 : ω (.inl y) = decide (z ∈ ξ.1)) (e2 : ∀ n : Fin (x.d.H.m - 1), ω (.inr (.inl (y, n))) = decide ((z, n.val) ∈ ξ.2.1))
    (A : ℝ) (n : Fin x.d.H.m) (k : Fin (x.d.I.grid n).nT) {q : Prop} [Decidable q] (hq : y ∈ (x.d.I.cfg n k false).U_phys ↔ q)
    {R : ℕ} (hR : ∀ i, R ≤ i → patSeq ξ z i = false) (hm : R + n.val ≤ x.d.H.m) :
    omegaFinalSign (x.d.I.cfg n k false) (fun _ => false) ((sched (privFam x.d.I) A stageSign n).seed k ω) y =
      if q then horizonFlipXor (fun r : Fin R => patSeq ξ z (n.val + r.val)) else false := by
  by_cases hx : q
  · rw [ite_eq_left hx]
    have h3 := hq.2 hx
    refine (dite_eq_left h3).trans ((Bool.false_xor _).trans ?_)
    refine Eq.trans ?_ (horizonFlipXor_tail (f := fun i => patSeq ξ z (n.val + i)) (R := R) (fun i hi => hR _ (by omega))
      (k := x.d.H.m - n.val) (by omega))
    exact congrArg horizonFlipXor (funext fun r => flips_run e1 e2 A n k h3 r)
  · rw [ite_eq_right hx]
    exact dite_eq_right fun h => hx (hq.1 h)

variable (ha hab hb D N β σ t₁) in
/-- Parameters of the members. -/
abbrev memP (_ : ℝ) (x : Mem ha hab hb D N β σ t₁) : ScaleParams := x.d.p.P ha hab hb

/-- Horizons of the members. -/
abbrev memH (κ : ℝ) (x : Mem ha hab hb D N β σ t₁) : HorizonConfig (memP ha hab hb D N β σ t₁ κ x) := x.d.H

/-- Schedules of the members. -/
abbrev memI (κ : ℝ) (x : Mem ha hab hb D N β σ t₁) : SchedInp (memP ha hab hb D N β σ t₁ κ x) (memH κ x) := x.d.I

/-- The stage `s` for the members. -/
abbrev memS (s : ℕ) (κ : ℝ) (x : Mem ha hab hb D N β σ t₁) : Fin (memH κ x).m := stg s x

/-- **The sample of a tile shows the pattern.** -/
theorem seedOn_run (h : Approach l C qs) (hS : StageShape l C (fun _ x => x.d.I) (fun _ x => stg s x) c) {ω : Smp ha hab hb D N β σ t₁}
    {ξ : Pat} (hω : SampleOn l C ω ξ) (A : ℝ → Mem ha hab hb D N β σ t₁ → ℝ) {w : Fin 3 → ℤ} (hw : ∀ a, 0 ≤ w a)
    (h0 : ∀ z ∈ nbox c w, ∀ a, 0 ≤ z a) :
    SeedOn (P := memP ha hab hb D N β σ t₁) (H := memH) (T := cfgF memI (memS s) w false) l C (seedF memI A (memS s) w ω)
      fun _ x (i : Win c w) => (coordChart 0 0 i.1 : Torus3D x.d.H.L) := by
  have hmem : ∀ i : Win c w, ∀ κ ∈ C, ∀ᶠ x in l κ, (coordChart 0 0 i.1 ∈
      (x.d.I.cfg (stg s x) (tileK x.d.I (stg s x) w) false).U_phys ↔ i.1 ∈ enlZ (tileZ c.b w) c.casc) := fun i κ hκ => by
    filter_upwards [hS.tile hw (nbox c w ∪ enlZ (tileZ c.b w) c.casc) hκ] with x hx
    rw [(hx false).phys, Finset.mem_image]
    constructor
    · rintro ⟨z, hz, h2⟩
      have h3 : z = i.1 := (hx false).inj (Finset.mem_union_right _ hz) (Finset.mem_union_left _ i.2) h2
      exact h3 ▸ hz
    · exact fun h => ⟨i.1, h, rfl⟩
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · have hb := hS.hb
    have hc0 : ∀ a, 0 ≤ cornerOf c.b 0 w a := fun a => by
      unfold cornerOf
      rw [Pi.zero_apply, add_zero, sub_zero]
      exact mul_nonneg (Int.natCast_nonneg _) (Int.ediv_nonneg (hw a) (Int.natCast_nonneg _))
    refine (stableOn_const fun i => if i < c.b ^ 3 then
      min (ξ.2.2 (s, cornerOf c.b 0 w, i)) (2 * (c.b ^ 3 - i) - 1) else 0).congr fun κ hκ => ?_
    filter_upwards [hω.seed _ hc0 s κ hκ, hS.side κ hκ, h.stg_ev s hκ, regAx_eventually (h.L κ hκ) hb hw,
      regAx_eventually (h.L κ hκ) hb hc0] with x e1 e2 e3 e4 e5
    exact (slots_run e3 hb (by rw [← e3]; exact e2) e4 e5 e1 (A κ x)).symm
  · refine (stableOn_const (if i.1 ∈ enlZ (tileZ c.b w) c.casc then patSeq ξ i.1 s else false)).congr fun κ hκ => ?_
    filter_upwards [hω.sign i.1 (h0 i.1 i.2) κ hκ, hω.flip i.1 (h0 i.1 i.2) κ hκ, hmem i κ hκ, h.stg_ev s hκ] with x e1 e2 h2 e3
    have h4 := next_run e1 e2 (A κ x) (stg s x) (tileK x.d.I (stg s x) w) h2
    refine Eq.trans ?_ h4.symm
    rw [e3]
  · obtain ⟨R, hR⟩ := patSeq_tail ξ i.1
    refine (stableOn_const (if i.1 ∈ enlZ (tileZ c.b w) c.casc then horizonFlipXor (fun r : Fin R => patSeq ξ i.1 (s + r.val))
      else false)).congr fun κ hκ => ?_
    filter_upwards [hω.sign i.1 (h0 i.1 i.2) κ hκ, hω.flip i.1 (h0 i.1 i.2) κ hκ, hmem i κ hκ, h.stg_ev s hκ,
      (h.m κ hκ).eventually_ge_atTop (R + s)] with x e1 e2 h2 e3 h5
    have h4 := final_run e1 e2 (A κ x) (stg s x) (tileK x.d.I (stg s x) w) h2 hR (by rw [e3]; exact h5)
    refine Eq.trans ?_ h4.symm
    simp only [e3]

end Seed

/-! ## 2. Clocks and parameters -/

section Clock

variable {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} {qs : ℝ} (h : Approach l C qs) (s : ℕ)
include h

lemma clk_stg {κ : ℝ} (hκ : κ ∈ C) : Tendsto (fun x => x.d.H.clock (stg s x).val) (l κ) (𝓝 (σ ^ 2 * qs ^ s)) :=
  (h.clock hκ s).congr' ((h.stg_ev s hκ).mono fun x e => by dsimp only; rw [e])

theorem clockOn_run : ClockOn l C (fun _ x => x.d.H) (fun _ x => stg s x) s fun _ => σ ^ 2 * qs ^ s where
  stage := fun _ hκ => h.stg_ev s hκ
  pos := fun _ _ => h.clock_lim_pos s
  t := fun _ hκ => clk_stg h s hκ
  pR :=
    { t := .of_tendsto fun _ hκ => clk_stg h s hκ
      w := .of_tendsto (y := 1 - qs) fun κ hκ => (h.q κ hκ).const_sub 1
      q := .of_tendsto fun κ hκ => h.q κ hκ
      mag := by
        refine .of_tendsto (y := Real.sqrt (σ ^ 2 * qs ^ 0 * (1 - qs ^ (s + 1)))) fun κ hκ => ?_
        have h1 := ((h.clock hκ 0).mul (((h.q κ hκ).pow (s + 1)).const_sub 1)).sqrt
        refine h1.congr' ((h.stg_ev s hκ).mono fun x e => ?_)
        change _ = Replay.reportMag x.z.σ x.q x.d.H.m ((stg s x).val + 1)
        rw [e, x.sigma, x.clock_eq]
        unfold Replay.reportMag Replay.clockM
        rw [pow_zero, mul_one]
      σ := .of_tendsto (y := σ) fun κ _ => tendsto_const_nhds.congr fun x => x.sigma.symm }
  dcol := ⟨min (1 / (10 : ℝ) ^ 27) (Freedman.etaPar / (100 * ((4096 : ℕ) : ℝ))) / 2, fun _ _ => .of_forall fun _ => rfl⟩

theorem cutOn_run [∀ κ, NeBot (l κ)] : CutOn l C (fun _ x => x.d.H) (fun _ x => stg s x)
    (fun _ x => resetK (x.d.p.q * crB a b) (x.d.H.clock (stg s x).val)) fun _ x => x.d.H.clock (stg s x).val ^ (6000 : ℕ) where
  damp := fun κ hκ => by
    obtain ⟨x₀, -⟩ := (h.kap κ hκ).exists
    refine ⟨qs * (σ ^ 2 * qs ^ s) * ((x₀.d.p.P ha hab hb).c_r / 2),
      mul_pos (mul_pos h.qs_mem.1 (h.clock_lim_pos s)) (half_pos (x₀.d.p.P ha hab hb).hcr_pos), ?_⟩
    exact ((h.q κ hκ).mul (clk_stg h s hκ)).mul_const _
  fac := h.kap
  res := .of_tendsto fun κ hκ => (clk_stg h s hκ).pow 6000
  res_low := fun κ hκ => by
    have h1 := pow_pos (h.clock_lim_pos s) 6000
    exact ⟨_, half_pos h1, (((clk_stg h s hκ).pow 6000).eventually_const_lt (half_lt_self h1)).mono fun _ hx => hx.le⟩
  lev := by
    obtain ⟨n, _, h1⟩ := h.size s (r := .pow (12 / crB a b) 6001 1) (by simp [runSizes])
    refine (stableOn_const n).congr fun κ hκ => ?_
    filter_upwards [h1 κ hκ, h.stg_ev s hκ] with x e1 e2
    rw [e2]
    exact (e1.1.symm.trans (resetK_eq (x.d.H.clock_pos s) x.hq.1 (crB_pos ha hab hb)).symm)

end Clock

/-! ## 3. Entering data -/

/-- **The entering data of all trials of stage `s`**, off finitely many energies. -/
theorem _root_.Anderson3D.PrefixStage.Mem.entries (x : Mem ha hab hb D N β σ t₁) (ω : x.d.Om) {n : Fin x.d.H.m} {s : ℕ}
    (hn : n.val = s) : ∃ S : Finset ℝ, ∀ E ∈ Ioo (bandU a b) (bandV a b), E ∉ S →
      SweepEntries (X := (x.d.H.clock n.val)⁻¹) (ω := ω) (D := schedLoc (privFam x.d.I) (aPass3 x.d.p.Cin) n
        ((stdStored x.d.I (x.d.p.q * crB a b) x.d.p.D x.d.p.D).tsub n)) (u := bandU a b) (v := bandV a b) (En := E)
        (p0 := x.d.run (bandU a b) (bandV a b) ω s) := by
  subst hn
  have hR := x.extra.viol.rows x.z
  obtain ⟨G, -⟩ := exists_dagRow x.c x.z
  exact ⟨(runOf hR G ω (n.val + 1) n.isLt).cuts, fun E hE hn => x.extra.stored x.z _ _ _ _ _ _ G ω n.val n.isLt E hE hn⟩

/-! ## 4. The sweep -/

/-- **The law of one trial gives the law of the sweep.** -/
theorem sweepAt_of_rule (hR : TrialRule (Mem ha hab hb D N β σ t₁)) : SweepAt ha hab hb D N β σ t₁ := by
  intro qs l C _ h s c hS ω ξ hω M _
  have hband := bandUV_spec ha hab hb
  have hin : RunIn l C (bandU a b) (bandV a b) (PrefixZero.cutSet (bandU a b) (bandV a b)) (fun _ x => x.d.I) (fun _ x => stg s x) c
      (fun _ x => aPass3 x.d.p.Cin) (fun _ x n => resetK (x.d.p.q * crB a b) (x.d.H.clock n.val)) (fun _ x n => x.d.H.clock n.val ^ (6000 : ℕ))
      ω (runAt ω s) s fun _ => σ ^ 2 * qs ^ s :=
    { shape := hS
      clock := clockOn_run h s
      cut := cutOn_run h s
      pass := (TameOn.const (aPass3 (2 * stage0Csp))).congr fun κ _ => .of_forall fun x => by
        change _ = aPass3 x.c.k.Cin
        rw [x.unif.fixed.Cin_eq]
      const := fun κ _ => .of_forall fun x => runAt_const ω s κ x
      entry := fun κ hκ => (h.stg_ev s hκ).mono fun x hx => x.entries (ω κ x) hx
      gap := fun w _ _ e _ he hlt z _ κ hκ => by
        obtain ⟨g, hg, h1⟩ := Approach.gap h hS ω he (colZ c.b w).val (fun _ x => chartOf x.d.I (stg s x) z) κ hκ
        exact ⟨g, hg, h1.mono fun x hx => hx hlt⟩
      seed := fun w hw h0 => seedOn_run h hS hω _ hw h0 }
  exact hin.sweepLaw hR (PrefixZero.meshSet_subset_cutSet _ _) (by linarith [hband.1]) (by linarith [hband.2.2.2.1])

/-- **Layer 4 of the limit law**: the tiles of a sweep, from the law of one trial. -/
theorem sweepInput_of_rule (hR : ∀ {D N : ℕ} {β σ t₁ : ℝ}, TrialRule (Mem ha hab hb D N β σ t₁)) : SweepInput ha hab hb :=
  ⟨fun _ _ => 1, fun _ _ => one_pos, fun _ => sweepAt_of_rule hR⟩

end

end Anderson3D.PrefixCommit
