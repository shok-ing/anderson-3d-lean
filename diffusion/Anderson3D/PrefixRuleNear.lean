import Anderson3D.PrefixRuleStage

/-!
# The concrete stored run reads only the sample near a site

The identity chart: one root, two samples which agree on the coordinates near `x₀`.  No condition on the seam.

* `tilingChart_near`, `resetChart_near`, `clearChart_near`, `stageChart_near`: one stage.
* `runPair_near`: after `j` stages, cuts and records at `x₀` agree.
* `LocalRule`: quantities which are computed from cuts and records in a ball in a covariant way.
* `readsNear_run`: such a quantity is `ReadsNear`.
* `hcov_run`: it takes equal values for matching samples at two roots with the same residue.  These are the hypotheses
  `hnear` and `hcov` of `localField_of_run`.
-/

namespace Anderson3D.PrefixRule

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapLoc Anderson3D.GapA.Exec
  Anderson3D.GapA.Sched Anderson3D.GapAProb Anderson3D.SweepReset Anderson3D.Multiscale Anderson3D.PrefixTree
  Anderson3D.GapCGlue Anderson3D.ResetGeom Anderson3D.GapBIn AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {I : SchedInp P H} {s : Fin H.m} {x₀ : Torus3D H.L}

lemma linf_tri {x y z : Torus3D H.L} {a b : ℕ} (h1 : torusLinfDist H.L x y ≤ a) (h2 : torusLinfDist H.L y z ≤ b) :
    torusLinfDist H.L x z ≤ a + b := (OrdinaryTile.torusLinfDist_triangle H.L x y z).trans (Nat.add_le_add h1 h2)

lemma cfgM_refl (k : Fin (I.grid s).nT) (aux : Bool) : CfgM 0 (I.cfg s k aux) (I.cfg s k aux) where
  col := rfl
  slots := by simp
  test := fun x => by rw [add_zero]
  q0 := fun x => by rw [add_zero]
  k0 := fun x => by rw [add_zero]
  phys := fun x => by rw [add_zero]
  cap := rfl
  aux := rfl

section Sample

variable {N J : ℕ} {ω ω' : FullOmega H.L H.m (PrivIx I) (PrivV I)} (hω : ∀ i, Near I N J x₀ i → ω i = ω' i)

include hω

lemma trueSign_near {x : Torus3D H.L} (hx : torusLinfDist H.L x₀ x ≤ N) : fullOmegaTrueSign ω x = fullOmegaTrueSign ω' x := by
  unfold fullOmegaTrueSign
  rw [hω (.inl x) hx]
  exact congrArg (fun f => reverseSignAt (ω' (.inl x)) f 1) (funext fun n => hω (.inr (.inl (x, n))) hx)

lemma seedM_near (hsJ : s.val < J) {k : Fin (I.grid s).nT} {y : Torus3D H.L} (hy : y ∈ (I.grid s).tile k)
    (hN : torusLinfDist H.L x₀ y + (2 * side H s.val + cascR H s.val I.B) ≤ N) :
    SeedM 0 ((fullEmb ((privFam I).S s k)).pull ω) ((fullEmb ((privFam I).S s k)).pull ω') where
  slot := fun j j' hj => by
    obtain rfl : j' = j := Fin.ext hj
    rw [fullEmb_slot, fullEmb_slot]
    exact congrArg (fun v : PrivV I ⟨s, k, j'⟩ => v.val) (hω (.inr (.inr ⟨s, k, j'⟩)) ⟨hsJ, y, hy, by omega⟩).symm
  phys := fun x hx hx' r => by
    have h1 : torusLinfDist H.L x₀ x ≤ N :=
      (linf_tri le_rfl ((I.grid s).enl_sub_ball hy hx)).trans hN
    refine fullEmb_phys _ _ ⟨x, hx⟩ ⟨x + 0, hx'⟩ ?_ (fun n => ?_) r
    · change ω (.inl x) = ω' (.inl (x + 0))
      rw [add_zero]; exact hω _ h1
    · change ω (.inr (.inl (x, n))) = ω' (.inr (.inl (x + 0, n)))
      rw [add_zero]; exact hω _ h1

/-- **The sweep.** -/
theorem tilingChart_near (hsJ : s.val < J) (A : ℝ) (Kg : Fin H.m → ℕ) (δg : Fin H.m → ℝ) :
    TilingChart (schedLoc (privFam I) A s (schedTsub I Kg δg s)) (schedLoc (privFam I) A s (schedTsub I Kg δg s)) ω ω'
      (I.color s) (I.color s) id id (torusLinfDist H.L) x₀ N (testR H s.val I.B + (2 * side H s.val + boxR H s.val I.B)) := by
  intro r hr z hz
  refine ⟨fun k hk => ⟨k, rfl, hk, ?_⟩, fun k hk => ⟨k, rfl, hk⟩⟩
  obtain ⟨y, hy, hyz⟩ := mem_enl.1 hk
  rw [OrdinaryTile.torusLinfDist_symm] at hyz
  have h0 := linf_tri hz hyz
  have h1 := side_cascR_le_boxR H s.val I.B
  have hB : ∀ x ∈ schedBox I s k, torusLinfDist H.L x₀ x ≤ r + (testR H s.val I.B + (2 * side H s.val + boxR H s.val I.B)) :=
    fun x hx => (linf_tri h0 ((I.grid s).enl_sub_ball hy hx)).trans (le_of_eq (Nat.add_assoc _ _ _))
  refine ⟨⟨fun x hx => ⟨x, hx, x, hB x hx, rfl, rfl⟩, fun x hx => ⟨x, hx, x, hB x hx, rfl, rfl⟩⟩, fun q q' hq => ?_,
    fun q q' hq e x x' hx _ _ => ?_⟩
  · exact schedTsub_local Kg δg s k q q' fun x hx => hq x x ⟨x, hB x hx, rfl, rfl⟩
  · obtain ⟨v, _, hv1, hv2⟩ := hx
    replace hv1 : x = v := hv1
    replace hv2 : x' = v := hv2
    rw [hv1, hv2]
    have hT : TileM 0 (sched (privFam I) A stageSign s) (sched (privFam I) A stageSign s) k k ω ω' :=
      ⟨cfgM_refl k false, cfgM_refl k true, seedM_near hω hsJ hy (by omega), rfl⟩
    have h2 := (tileRes_shift (D := schedLoc (privFam I) A s (schedTsub I Kg δg s))
      (D' := schedLoc (privFam I) A s (schedTsub I Kg δg s)) (r := q) (r' := q') hT rfl
      (fun x => by rw [add_zero]) e fun x (hx : x ∈ schedBox I s k) => by
        rw [add_zero]; exact (hq x x ⟨x, hB x hx, rfl, rfl⟩).symm).2 v
    rw [add_zero] at h2
    exact h2.symm

omit hω in
/-- **A stored reset.** -/
theorem resetChart_near (kf : Factor) (C₁ c_r τ : ℝ) :
    ResetChart (resetLoc H.L kf C₁ c_r τ) (resetLoc H.L kf C₁ c_r τ) id id (torusLinfDist H.L) x₀ N
      ((resetDepth C₁ τ + 1) * resetRad τ) := by
  intro r hr z hz
  have hin : ∀ y ∈ resetNb C₁ τ z, torusLinfDist H.L x₀ y ≤ r + (resetDepth C₁ τ + 1) * resetRad τ := fun y hy =>
    linf_tri hz ((SweepReset.torusLinfDist_le_torusL1Dist _ y).trans (mem_l1B.1 hy))
  have hOK := resetLocOK (L := H.L) (by have := H.hL_ge8; omega) kf C₁ c_r τ
  refine ⟨⟨fun y hy => ⟨y, hy, y, hin y hy, rfl, rfl⟩, fun y hy => ⟨y, hy, y, hin y hy, rfl, rfl⟩⟩, fun q q' hq => ?_⟩
  have h : ∀ y ∈ resetNb C₁ τ z, q y = q' y := fun y hy => hq y y ⟨y, hin y hy, rfl, rfl⟩
  exact ⟨hOK.sub _ _ _ h, hOK.val _ _ _ h⟩

/-- **The clearing step.** -/
theorem clearChart_near (B0 : ℕ) (C : ℝ) :
    ClearChart (clearLoc P H (PrivIx I) (PrivV I) B0 C s) (clearLoc P H (PrivIx I) (PrivV I) B0 C s) ω ω' id id
      (torusLinfDist H.L) x₀ N (2 * clearRad H s) := by
  refine ⟨rfl, fun r hr => ⟨fun c c' => c' = c ∧ ∃ z, torusLinfDist H.L x₀ z ≤ r ∧ z ∈ recBall H s c, ?_, ?_⟩⟩
  · intro z hz
    refine ⟨⟨fun c hc => ⟨c, hc, rfl, z, hz, (Finset.mem_filter.1 hc).2⟩,
      fun c hc => ⟨c, hc, rfl, z, hz, (Finset.mem_filter.1 hc).2⟩⟩, trueSign_near hω (hz.trans (by omega))⟩
  · rintro _ c ⟨rfl, z, hz, hzc⟩
    have hin : ∀ y ∈ recBall H s c, torusLinfDist H.L x₀ y ≤ r + 2 * clearRad H s := fun y hy => by
      have h1 := mem_recBall_iff.1 hzc
      have h2 := mem_recBall_iff.1 hy
      have h3 := torusL1Dist_triangle H.L z c y
      rw [torusL1Dist_comm H.L z c] at h3
      exact linf_tri hz ((SweepReset.torusLinfDist_le_torusL1Dist _ y).trans (by omega))
    refine ⟨⟨fun y hy => ⟨y, hy, y, hin y hy, rfl, rfl⟩, fun y hy => ⟨y, hy, y, hin y hy, rfl, rfl⟩⟩, fun q q' hq => ?_⟩
    have h1 : ∀ x ∈ recBall H s c, toSiteRec (q x) = toSiteRec (q' x) := fun x hx =>
      congrArg toSiteRec (hq x x ⟨x, hin x hx, rfl, rfl⟩)
    have h2 := fun K => dec_sign (P := P) (B0 := B0) (C := C) (R := fun x => toSiteRec (q x)) (K := K)
      fun x (hx : x ∈ recBall H s c) => trueSign_near hω ((hin x hx).trans hr)
    refine ⟨funext fun K => (h2 K).1.trans (decCuts_rec h1), fun K E v _ => ?_⟩
    have h3 := congrFun ((h2 K).2.trans (decAt_rec h1)) E
    constructor
    · change _ ∈ (decAt P H B0 C s c ω (fun x => toSiteRec (q x)) K E).V ↔ _
      rw [h3]; exact Iff.rfl
    · change _ ∈ (decAt P H B0 C s c ω (fun x => toSiteRec (q x)) K E).F ↔ _
      rw [h3]; exact Iff.rfl

/-- Radius read by stage `s`, seam included. -/
def nearRad (I : SchedInp P H) (D₁ D₂ : ℝ) (l : ℕ) : ℕ :=
  P.Nc * (testR H l I.B + (2 * side H l + boxR H l I.B)) +
    (resetDepth D₁ (H.clock (l + 1)) + 1) * resetRad (H.clock (l + 1)) + 2 * Nat.floor (H.clock (l + 1) ^ (-10 : ℝ)) +
    (resetDepth D₂ (H.clock (l + 1)) + 1) * resetRad (H.clock (l + 1))

/-- **One stage.** -/
theorem stageChart_near (hsJ : s.val < J) (hclk : H.clock s.val ≤ schedTstar I.B) (A : ℝ) (B0 : ℕ) (C c_r D₁ D₂ : ℝ)
    (S0 : Stage0StartData P H) :
    let D := schedRunLoc (privFam I) A B0 C (stdStored I c_r D₁ D₂) S0
    StageChart D D ω ω' id id (torusLinfDist H.L) x₀ N s s P.Nc
      (testR H s.val I.B + (2 * side H s.val + boxR H s.val I.B))
      ((resetDepth D₁ (H.clock (s.val + 1)) + 1) * resetRad (H.clock (s.val + 1))) (2 * clearRad H s)
      ((resetDepth D₂ (H.clock (s.val + 1)) + 1) * resetRad (H.clock (s.val + 1))) := by
  have hanc : ∀ k, chargeSite I s k ∈ (I.cfg s k false).Q_test := fun k => subset_enl _ _ (chargeSite_mem I s k)
  have h1 := tilingChart_near hω hsJ A (fun s => resetK c_r (H.clock s.val)) fun s => (H.clock s.val) ^ (6000 : ℕ)
  have h2 : ∀ D₀ : ℝ, ResetChart (resetLoc H.L H.κ D₀ c_r (H.clock (s.val + 1))) (resetLoc H.L H.κ D₀ c_r (H.clock (s.val + 1)))
      id id (torusLinfDist H.L) x₀ N ((resetDepth D₀ (H.clock (s.val + 1)) + 1) * resetRad (H.clock (s.val + 1))) :=
    fun D₀ => resetChart_near _ _ _ _
  have h3 := clearChart_near (s := s) hω B0 C
  have hdis : ∀ j k, j ≠ k → I.color s j = I.color s k → Disjoint (schedBox I s j) (schedBox I s k) := fun j k =>
    schedBox_disjoint I s hclk
  intro D
  constructor
  · exact hanc
  · exact hanc
  · exact ⟨I.color s, I.color s, rfl, rfl, hdis, hdis, h1⟩
  · exact h2 D₁
  · exact h3
  · exact h2 D₂
  · exact Iff.rfl

/-- **The run near a site reads only the sample near the site.** -/
theorem runPair_near (hj : J ≤ H.m) (hclk : ∀ s < J, H.clock s ≤ schedTstar I.B) (A : ℝ) (B0 : ℕ) (C c_r D₁ D₂ : ℝ)
    (S0 : Stage0StartData P H) {r : ℕ} (hr : r + ∑ l ∈ Finset.range J, nearRad I D₁ D₂ l ≤ N) {x : Torus3D H.L}
    (hx : torusLinfDist H.L x₀ x ≤ r) :
    let D := schedRunLoc (privFam I) A B0 C (stdStored I c_r D₁ D₂) S0
    (runPair D P.u P.v ω J).1 x = (runPair D P.u P.v ω' J).1 x ∧
      ∀ E, (runPair D P.u P.v ω J).2 E x = (runPair D P.u P.v ω' J).2 E x := by
  intro D
  have hOK : RunLocOK D P.u P.v := schedRunLocOK _ _ _ _ (stdStored_ok I c_r D₁ D₂) S0
  refine runPair_chart (D := D) (D' := D) (z₀ := x₀) (N := N) (e := id) (e' := id) (d := torusLinfDist H.L)
    hOK hOK hj hj (n := fun _ => P.Nc) (a := fun l => testR H l I.B + (2 * side H l + boxR H l I.B))
    (b₁ := fun l => (resetDepth D₁ (H.clock (l + 1)) + 1) * resetRad (H.clock (l + 1)))
    (c := fun l => 2 * Nat.floor (H.clock (l + 1) ^ (-10 : ℝ)))
    (b₂ := fun l => (resetDepth D₂ (H.clock (l + 1)) + 1) * resetRad (H.clock (l + 1))) rfl (fun _ _ _ => rfl)
    (fun i hi => ?_) J le_rfl r hr x x ⟨x, hx, rfl, rfl⟩
  exact stageChart_near (s := ⟨i, hi.trans_le hj⟩) hω hi (hclk i hi) A B0 C c_r D₁ D₂ S0

end Sample

/-! ## Quantities of the run at a site -/

/-- Cuts and records. -/
abbrev PairSt (H : HorizonConfig P) : Type := (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)

/-- **A local rule of radius `r`**, applied to the states after `0, 1, 2, …` stages: at two roots, equal cuts and records after `0..J`
stages in the ball of radius `r` give equal values.  Examples: a function of finitely many records at fixed displacements; a covariant
map which reads a ball. -/
def LocalRule {X : Type} (J r : ℕ) (Φ : (ℕ → PairSt H) → Torus3D H.L → X) : Prop :=
  ∀ (t t' : Fin 3 → ℤ) (p p' : ℕ → PairSt H),
    (∀ j ≤ J, PairMatch (chartRel (coordChart 0 t) (coordChart 0 t') (zball dZ 0 r)) Eq (p j) (p' j)) →
      Φ p (Operator.projTorus H.L t) = Φ p' (Operator.projTorus H.L t')

/-- Finitely many local rules together. -/
lemma LocalRule.comp {X Y : Type} {W : Type} {J r : ℕ} {Φ : W → (ℕ → PairSt H) → Torus3D H.L → X}
    (h : ∀ i, LocalRule J r (Φ i)) (F : (W → X) → Y) : LocalRule J r fun p x => F fun i => Φ i p x :=
  fun t t' p p' hp => congrArg F (funext fun i => h i t t' p p' hp)

lemma LocalRule.mono {X : Type} {J J' r r' : ℕ} (hJ : J ≤ J') (hr : r ≤ r') {Φ : (ℕ → PairSt H) → Torus3D H.L → X}
    (h : LocalRule J r Φ) : LocalRule J' r' Φ := fun t t' p p' hp => h t t' p p' fun j hj => (hp j (hj.trans hJ)).mono (by
  rintro x x' ⟨z, hz, h1, h2⟩
  exact ⟨z, le_trans (show dZ 0 z ≤ r from hz) hr, h1, h2⟩)

lemma proj_chart {L : ℕ} (t : Fin 3 → ℤ) : Operator.projTorus L t = coordChart 0 t 0 := by
  funext a
  change ((t a : ℤ) : ZMod L) = (0 : Torus3D L) a + (((0 : ℤ) + t a : ℤ) : ZMod L)
  rw [Pi.zero_apply, zero_add, zero_add]

lemma chart_add {L : ℕ} (t w : Fin 3 → ℤ) : coordChart (0 : Torus3D L) t w = Operator.projTorus L t + Operator.projTorus L w := by
  funext a
  change (0 : Torus3D L) a + ((w a + t a : ℤ) : ZMod L) = ((t a : ℤ) : ZMod L) + ((w a : ℤ) : ZMod L)
  rw [Pi.zero_apply, zero_add]; push_cast; ring

lemma dZ_self (z : Fin 3 → ℤ) : dZ z z = 0 := Nat.le_zero.1 (dZ_le.2 fun a => by simp)

/-- A local rule seen from a displaced root. -/
lemma LocalRule.shift {X : Type} {J r k : ℕ} {Φ : (ℕ → PairSt H) → Torus3D H.L → X} (h : LocalRule J r Φ) {w : Fin 3 → ℤ}
    (hw : dZ 0 w ≤ k) : LocalRule J (k + r) fun p x => Φ p (x + Operator.projTorus H.L w) := by
  intro t t' p p' hp
  have e : ∀ t : Fin 3 → ℤ, Operator.projTorus H.L t + Operator.projTorus H.L w = Operator.projTorus H.L (w + t) := fun t => by
    rw [← chart_add]
    funext a
    change (0 : Torus3D H.L) a + ((w a + t a : ℤ) : ZMod H.L) = (((w + t) a : ℤ) : ZMod H.L)
    rw [Pi.zero_apply, zero_add]; rfl
  dsimp only
  rw [e, e]
  refine h _ _ p p' fun j hj => (hp j hj).mono ?_
  have e2 : ∀ (t z : Fin 3 → ℤ), coordChart (0 : Torus3D H.L) (w + t) z = coordChart 0 t (w + z) := fun t z => by
    funext a
    change (0 : Torus3D H.L) a + ((z a + (w a + t a) : ℤ) : ZMod H.L) = (0 : Torus3D H.L) a + ((w a + z a + t a : ℤ) : ZMod H.L)
    congr 2; ring
  rintro x x' ⟨z, hz, h1, h2⟩
  refine ⟨w + z, ?_, h1.trans (e2 t z), h2.trans (e2 t' z)⟩
  change dZ 0 (w + z) ≤ k + r
  rw [dZ_le]; intro a
  have h3 := dZ_le.1 hw a
  have h4 := dZ_le.1 (show dZ 0 z ≤ r from hz) a
  simp only [Pi.zero_apply, Pi.add_apply] at h3 h4 ⊢
  omega

/-- Cuts and records at the root after `j ≤ J` stages. -/
lemma localRule_state {X : Type} {J j : ℕ} (hj : j ≤ J) (F : Finset ℝ → (ℝ → SRec) → X) :
    LocalRule (H := H) J 0 fun p x => F ((p j).1 x) fun E => (p j).2 E x := fun t t' p p' hp => by
  obtain ⟨h1, h2⟩ := hp j hj _ _ ⟨0, show dZ 0 0 ≤ 0 from (dZ_self 0).le, proj_chart t, proj_chart t'⟩
  exact congrArg₂ F h1 (funext h2)

/-- The state of the concrete run after `J` stages. -/
def stRun (I : SchedInp P H) (A : ℝ) (B0 : ℕ) (C c_r D₁ D₂ : ℝ) (S0 : Stage0StartData P H) (J : ℕ)
    (ω : FullOmega H.L H.m (PrivIx I) (PrivV I)) : PairSt H :=
  runPair (schedRunLoc (privFam I) A B0 C (stdStored I c_r D₁ D₂) S0) P.u P.v ω J

variable {A : ℝ} {B0 : ℕ} {C c_r D₁ D₂ : ℝ} {S0 : Stage0StartData P H} {J N : ℕ}

lemma _root_.Anderson3D.PrefixTree.Near.stage {J' : ℕ} (hJ : J ≤ J') {x : Torus3D H.L} {i : FullCoord H.L H.m (PrivIx I)}
    (h : Near I N J x i) : Near I N J' x i := by
  rcases i with y | y | c
  · exact h
  · exact h
  · exact ⟨h.1.trans_le hJ, h.2⟩

/-- **Finite range** (`hnear`). -/
theorem readsNear_run (hj : J ≤ H.m) (hclk : ∀ s < J, H.clock s ≤ schedTstar I.B) {r : ℕ} {Φ : (ℕ → PairSt H) → Torus3D H.L → ℝ}
    (hΦ : LocalRule J r Φ) (hr : r + ∑ l ∈ Finset.range J, nearRad I D₁ D₂ l ≤ N) (x : Torus3D H.L) :
    ReadsNear I N J x fun ω => Φ (fun j => stRun I A B0 C c_r D₁ D₂ S0 j ω) x := fun ω ω' h => by
  obtain ⟨t, rfl⟩ : ∃ t : Fin 3 → ℤ, Operator.projTorus H.L t = x :=
    ⟨fun a => ((x a).val : ℤ), funext fun a => by change (((x a).val : ℤ) : ZMod H.L) = x a; push_cast; exact ZMod.natCast_zmod_val _⟩
  refine hΦ t t _ _ fun j hjJ => ?_
  rintro y y' ⟨z, hz, h1, h2⟩
  obtain rfl : y = y' := h1.trans h2.symm
  refine runPair_near (J := j) (fun i hi => h i (hi.stage hjJ)) (hjJ.trans hj) (fun s hs => hclk s (hs.trans_le hjJ)) A B0 C c_r
    D₁ D₂ S0 ((Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hjJ)) r).trans hr) ?_
  rw [proj_chart]
  exact (linf_chart_iff 0 t 0 r y).2 ⟨z, hz, h1⟩

lemma _root_.Anderson3D.PrefixTree.SampleMatch.mono {t t' z₀ : Fin 3 → ℤ} {N N' J J' : ℕ} (hN : N ≤ N') (hJ : J ≤ J') {ω ω' : FullOmega H.L H.m (PrivIx I) (PrivV I)}
    (h : SampleMatch I I t t' z₀ N' J' ω ω') : SampleMatch I I t t' z₀ N J ω ω' where
  sign := fun z hz => h.sign z (hz.trans hN)
  flip := fun z hz => h.flip z (hz.trans hN)
  seed := fun z hz s s' hs hsJ => h.seed z (hz.trans hN) s s' hs (hsJ.trans_le hJ)

/-- **Covariance** (`hcov`). -/
theorem hcov_run (hj : J ≤ H.m) (ho : ∀ s < J, I.o s = 0) (ho0 : I.o 0 = 0)
    (hL : ∀ s : Fin H.m, s.val < J → LargeAt H s) (hclk : ∀ s < J, H.clock s ≤ schedTstar I.B)
    {t t' : Fin 3 → ℤ} (hd : ∀ s < J, ∀ a, ((8 * side H s : ℕ) : ℤ) ∣ t' a - t a)
    (hreg : ∀ s : Fin H.m, s.val < J → ∀ w, dZ 0 w ≤ N → NoSeam s t t' w)
    {r : ℕ} {Φ : (ℕ → PairSt H) → Torus3D H.L → ℝ} (hΦ : LocalRule J r Φ)
    (hr : r + ∑ l ∈ Finset.range J, nearRad I D₁ D₂ l ≤ N)
    {ω ω' : FullOmega H.L H.m (PrivIx I) (PrivV I)} (hω : SampleMatch I I t t' 0 N J ω ω') :
    Φ (fun j => stRun I A B0 C c_r D₁ D₂ S0 j ω) (Operator.projTorus H.L t) =
      Φ (fun j => stRun I A B0 C c_r D₁ D₂ S0 j ω') (Operator.projTorus H.L t') := by
  refine hΦ t t' _ _ fun j hjJ => ?_
  have hle : ∑ l ∈ Finset.range j, (if h : l < H.m then stageRad I D₁ D₂ ⟨l, h⟩ else 0) ≤
      ∑ l ∈ Finset.range J, nearRad I D₁ D₂ l := by
    refine (Finset.sum_le_sum fun l hl => ?_).trans (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hjJ))
    rw [dite_eq_left (((Finset.mem_range.1 hl).trans_le hjJ).trans_le hj)]
    unfold stageRad nearRad clearRad
    dsimp only
    gcongr
    omega
  have h := runPair_std (z₀ := 0) (r := r) (hjJ.trans hj) (hω.mono le_rfl hjJ)
    (fun s hs => (ho s (hs.trans_le hjJ)).trans ho0.symm) (fun s hs => hL s (hs.trans_le hjJ))
    (fun s hs => hclk s (hs.trans_le hjJ)) (fun s hs => hd s (hs.trans_le hjJ)) (fun s hs => hreg s (hs.trans_le hjJ))
    A B0 C c_r D₁ D₂ S0 ((Nat.add_le_add_left hle r).trans hr)
  rw [ho0] at h
  exact h

end

end Anderson3D.PrefixRule
