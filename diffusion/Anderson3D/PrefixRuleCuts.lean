import Anderson3D.PrefixRuleArc
import Anderson3D.PrefixRuleSched
import Anderson3D.GapASchedCuts2

/-!
# Cuts and stored resets of translated tiles

* `boxCuts_shift`, `entCuts_shift`, `schedTsub_shift`: the cuts of a tile.
* `oneCuts_shift`, `resetCuts_shift`, `storedReset_shift`: cuts and values of a stored reset.
* `tilingChart_std`, `resetChart_std`: the hypotheses `TilingChart` and `ResetChart` of a stage, for the concrete
  stored data and a shift by a multiple of the period.  The order of the slots is the only hypothesis on a definition.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixRule

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapLoc Anderson3D.GapA.Exec
  Anderson3D.GapA.Sched Anderson3D.GapAProb Anderson3D.SweepReset Anderson3D.Multiscale Anderson3D.PrefixTree
  Anderson3D.GapCGlue Anderson3D.ResetGeom AndersonTools

noncomputable section

/-! ## Cuts of a box -/

section Mat

open GreedyCuts

/-- Test of a mesh. -/
def MeshP (Q : ℝ → ℝ → Prop) (n : ℕ) : Prop := ∀ k < 2 ^ n, Q (mesh n k) (mesh n (k + 1))

open Classical in
/-- `matCuts` as a function of the oscillation test, the old cuts and the size. -/
def cutsOf (Q : ℝ → ℝ → Prop) (A : Finset ℝ) (n K : ℕ) : Finset ℝ :=
  if n = 0 then ∅ else A.filter (fun e => 8 < |e|) ∪
    if h : ∃ n : ℕ, MeshP Q n then
      (Finset.range (3 * oldNum n K + 2)).image fun k =>
        mesh (Nat.find h) (PrefixLemma.gidx Q (mesh (Nat.find h)) (2 ^ Nat.find h) k)
    else ∅

lemma matCuts_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (S : Finset ι) (kf : Factor) (K : ℕ)
    (δ : ℝ) : matCuts M S kf K δ =
      cutsOf (EntOsc M S (kf.val * δ)) (activeResolventCuts M S (2 * K) (δ / 2)) (Fintype.card ι) K := rfl

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {M : Matrix ι ι ℂ}
  {M' : Matrix κ κ ℂ} (hM : M'.submatrix e e = M) {S : Finset ι} {S' : Finset κ} (hS : ∀ i, e i ∈ S' ↔ i ∈ S)

include hM hS

lemma entOsc_equiv (ε a b : ℝ) : EntOsc M' S' ε a b ↔ EntOsc M S ε a b := by
  have hinv : ∀ (E : ℝ) i j, (M' - (E : ℂ) • 1)⁻¹ (e i) (e j) = (M - (E : ℂ) • 1)⁻¹ i j := fun E i j => by
    have h1 : (M' - (E : ℂ) • 1).submatrix e e = M - (E : ℂ) • 1 := by
      ext i j
      simp only [← hM, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        EmbeddingLike.apply_eq_iff_eq]
    rw [← h1, Matrix.inv_submatrix_equiv]; rfl
  unfold EntOsc
  refine forall₂_congr fun E _ => forall₂_congr fun E' _ => ?_
  constructor
  · intro h i hi j hj
    have := h (e i) ((hS i).2 hi) (e j) ((hS j).2 hj)
    rwa [hinv, hinv] at this
  · intro h i' hi j' hj
    obtain ⟨i, rfl⟩ := e.surjective i'
    obtain ⟨j, rfl⟩ := e.surjective j'
    rw [hinv, hinv]
    exact h i ((hS i).1 hi) j ((hS j).1 hj)

/-- The cuts do not depend on the numbering of the index set. -/
theorem matCuts_equiv (kf : Factor) (K : ℕ) (δ : ℝ) : matCuts M' S' kf K δ = matCuts M S kf K δ := by
  have h1 : EntOsc M' S' (kf.val * δ) = EntOsc M S (kf.val * δ) := by
    funext a b; exact propext (entOsc_equiv e hM hS _ a b)
  rw [matCuts_eq, matCuts_eq, h1, arc_equiv e hM hS, Fintype.card_congr e]

end Mat

lemma boxCuts_shift {L : ℕ} [NeZero L] {d : Torus3D L} {Q Q' A A' : Finset (Torus3D L)} (hQ : Sh d Q Q')
    (hA : Sh d A A') {y y' : Torus3D L → ℂ} (hy : ShF d y y') (kf : Factor) (K : ℕ) (δ : ℝ) :
    boxCuts kf Q' A' y' K δ = boxCuts kf Q A y K δ := by
  unfold boxCuts
  refine matCuts_equiv hQ.equiv (cutMat_shift' hQ (fun x _ => hy x) 0) (fun i => ?_) kf K δ
  rw [Finset.mem_filter, Finset.mem_filter, hQ.equiv_val]
  simp only [Finset.mem_univ, true_and]
  exact hA i.1

section Tile

variable {P : ScaleParams} {H : HorizonConfig P} {s l l' : ℕ}
variable {d : Torus3D H.L} {T : TileConfig P H s l} {T' : TileConfig P H s l'}
variable {B B' : Finset (Torus3D H.L)}

theorem entCuts_shift (hT : CfgM d T T') (hB : Sh d B B') {rec rec' : Torus3D H.L → SiteData} (hr : ShF d rec rec')
    {mass mass' : Torus3D H.L → ℝ} (hm : ShF d mass mass') {sgn sgn' : Torus3D H.L → Bool} (hσ : ShF d sgn sgn')
    (K : ℕ) (δ : ℝ) : entCuts T' B' rec' mass' sgn' K δ = entCuts T B rec mass sgn K δ := by
  have h := locInit_shift hT hB hr hm hσ 0
  unfold entCuts
  refine boxCuts_shift (trimBox_shift hB h.site) (active_shift h.site) (fun x => ?_) _ K δ
  unfold mixedDiag; rw [h.site x, h.mass x]; rfl

variable {I : SchedInp P H} {s : Fin H.m} {t t' w z₀ : Fin 3 → ℤ} {N M : ℕ}

/-- **Equal cuts of two matching tiles.** -/
theorem schedTsub_shift (hd : ∀ a, ((8 * side H s.val : ℕ) : ℤ) ∣ t' a - t a) (hw : NoSeam s t t' w)
    (ho : SlotOrd I s t t' w) (hM : dZ z₀ w + (side H s.val + boxR H s.val I.B) ≤ M) {r r' : Torus3D H.L → SRec}
    (hr : RecMatch (chartRel (coordChart (I.o s.val) t) (coordChart (I.o s.val) t') (zball dZ z₀ M)) Eq r r')
    (Kg : Fin H.m → ℕ) (δg : Fin H.m → ℝ) :
    schedTsub I Kg δg s (tileAt I s t w) r = schedTsub I Kg δg s (tileAt I s t' w) r' := by
  have h1 : ShF (dv H.L t t') r fun y => r (y - dv H.L t t') := fun x => by dsimp only; rw [add_sub_cancel_right]
  have h2 : schedTsub I Kg δg s (tileAt I s t' w) r' =
      schedTsub I Kg δg s (tileAt I s t' w) fun y => r (y - dv H.L t t') :=
    schedTsub_local Kg δg s _ _ _ fun y hy => by
      obtain ⟨x, hx, hS⟩ := (nbhd_match (I := I) hd hw (boxR H s.val I.B)).2 y hy
      obtain rfl := chartRel_dv hS
      obtain ⟨z, hz, h3, h4⟩ := hS
      rw [add_sub_cancel_right]
      exact (hr _ _ ⟨z, (dZ_triangle le_rfl hz).trans hM, h3, h4⟩).symm
  rw [h2]
  funext K
  have hf := cfgM_sched hd hw ho false
  have ht := cfgM_sched hd hw ho true
  have hB : Sh (dv H.L t t') (schedBox I s (tileAt I s t w)) (schedBox I s (tileAt I s t' w)) := nbhd_shift hd hw _
  have hsg := sign_shift (fun a : ℝ => decide (0 < a)) h1
  have e1 := entCuts_shift hf hB (site_shift h1) (recMass_shift h1) hsg (Kg s) (δg s)
  have e2 := entCuts_shift ht hB (reject_shift hf.test (site_shift h1)) (recMass_shift h1) hsg (Kg s) (δg s)
  exact (congrArg₂ (fun A B : Finset ℝ => A ∪ B) e1 e2).symm

/-- **The sweep of the concrete stored data in two charts of one torus.** -/
theorem tilingChart_std {J : ℕ} {ω ω' : FullOmega H.L H.m (PrivIx I) (PrivV I)}
    (hω : SampleMatch I I t t' z₀ N J ω ω') (h0 : I.o s.val = I.o 0) (hsJ : s.val < J)
    (hd : ∀ a, ((8 * side H s.val : ℕ) : ℤ) ∣ t' a - t a) (hreg : ∀ w, dZ z₀ w ≤ N → NoSeam s t t' w)
    (ho : ∀ w, dZ z₀ w ≤ N → SlotOrd I s t t' w) (A : ℝ) (Kg : Fin H.m → ℕ) (δg : Fin H.m → ℝ) :
    TilingChart (schedLoc (privFam I) A s (schedTsub I Kg δg s)) (schedLoc (privFam I) A s (schedTsub I Kg δg s)) ω ω'
      (I.color s) (I.color s) (coordChart (I.o s.val) t) (coordChart (I.o s.val) t') dZ z₀ N
      (testR H s.val I.B + (side H s.val + boxR H s.val I.B)) :=
  tilingChart_shift hω h0 hsJ hd hreg ho A fun w _ hM _ _ _ hr =>
    schedTsub_shift hd (hreg w (by omega)) (ho w (by omega)) hM hr Kg δg

end Tile

/-! ## Stored resets -/

section Reset

variable {P : ScaleParams} {H : HorizonConfig P} {d : Torus3D H.L}

lemma l1B_shift (d x : Torus3D H.L) (R : ℕ) : Sh d (l1B x R) (l1B (x + d) R) := fun y => by
  rw [mem_l1B, mem_l1B, l1_shift]

variable {g g' : GlobalStageState H.L}

lemma oneCuts_shift (hg : ShF d g.site g'.site) (ht : g'.t = g.t) (kf : Factor) (c_r : ℝ) :
    ShF d (oneCuts kf c_r g) (oneCuts kf c_r g') := fun x => by
  unfold oneCuts
  rw [ht]
  refine boxCuts_shift (trimBox_shift (l1B_shift d x _) hg) (active_shift hg) (fun y => ?_) _ _ _
  unfold GapLoc.storedDiag GlobalStageState.physDiag withR
  dsimp only
  rw [hg y, ht]

theorem resetCuts_shift (hg : ShF d g.site g'.site) (ht : g'.t = g.t) (kf : Factor) (C₁ c_r : ℝ) :
    ShF d (resetCuts kf C₁ c_r g) (resetCuts kf C₁ c_r g') := fun x => by
  unfold resetCuts
  rw [ht, (l1B_shift d x _).eq_map]
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
    exact ⟨y, hy, by rw [← oneCuts_shift hg ht kf c_r y]; exact he⟩
  · rintro ⟨y, hy, he⟩
    exact ⟨_, ⟨y, hy, rfl⟩, by rw [← oneCuts_shift hg ht kf c_r y] at he; exact he⟩

lemma resetBoxMap_shift (hg : ShF d g.site g'.site) (ht : g'.t = g.t) (hE : g'.E = g.E)
    {R R' : Torus3D H.L → Finset (Torus3D H.L)} (hR : ∀ x, Sh d (R x) (R' (x + d))) {r r' : Torus3D H.L → ℂ}
    (hr : ShF d r r') : ShF d (resetBoxMap R g r) (resetBoxMap R' g' r') := fun x => by
  have hG := boxRes_shift (mass := fun _ => (1 : ℝ)) (mass' := fun _ => (1 : ℝ)) (hR x) (g := withR g r) (g' := withR g' r')
    (fun y => by unfold withR; dsimp only; rw [hg y, hr y]) hE (fun _ => rfl) g.t x x
  rw [resetBoxMap_eq, resetBoxMap_eq, ht, hG, hg x, hr x]

theorem storedReset_shift (hg : ShF d g.site g'.site) (ht : g'.t = g.t) (hE : g'.E = g.E)
    {R R' : Torus3D H.L → Finset (Torus3D H.L)} (hR : ∀ x, Sh d (R x) (R' (x + d))) (M : ℕ) :
    ShF d (storedReset R M g) (storedReset R' M g') := by
  unfold storedReset
  induction M with
  | zero => exact fun x => congrArg SiteData.rStored (hg x)
  | succ M ih =>
    intro x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact resetBoxMap_shift hg ht hE hR ih x

/-- **Two charts of one torus, one stored reset.** -/
theorem resetChart_std (o : Torus3D H.L) (t t' z₀ : Fin 3 → ℤ) (N : ℕ) (kf : Factor) (C₁ c_r τ : ℝ) :
    ResetChart (resetLoc H.L kf C₁ c_r τ) (resetLoc H.L kf C₁ c_r τ) (coordChart o t) (coordChart o t') dZ z₀ N
      ((resetDepth C₁ τ + 1) * resetRad τ) := by
  intro r hr z hz
  have hin : ∀ y, y ∈ resetNb C₁ τ (coordChart o t z) →
      ∃ v, dZ z₀ v ≤ r + (resetDepth C₁ τ + 1) * resetRad τ ∧ y = coordChart o t v := fun y hy => by
    obtain ⟨v, hv, rfl⟩ := (linf_chart_iff o t z _ y).mp
      ((torusLinfDist_le_torusL1Dist H.L _ y).trans (mem_l1B.1 hy))
    exact ⟨v, dZ_triangle hz hv, rfl⟩
  have hNb : Sh (dv H.L t t') (resetNb C₁ τ (coordChart o t z)) (resetNb C₁ τ (coordChart o t' z)) := by
    rw [chart_dv o t t' z]; exact l1B_shift _ _ _
  refine ⟨⟨fun y hy => ?_, fun y hy => ?_⟩, fun q q' hq => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hin y hy
    exact ⟨coordChart o t' v, by rw [chart_dv o t t' v]; exact (hNb _).2 hy, v, hv, rfl, rfl⟩
  · obtain ⟨x, rfl⟩ := exists_shift (dv H.L t t') y
    have hx := (hNb _).1 hy
    obtain ⟨v, hv, rfl⟩ := hin x hx
    exact ⟨_, hx, v, hv, rfl, (chart_dv o t t' v).symm⟩
  have hL : 3 ≤ H.L := by have := H.hL_ge8; omega
  have hOK := resetLocOK hL kf C₁ c_r τ
  have h1 : ShF (dv H.L t t') q fun y => q (y - dv H.L t t') := fun x => by dsimp only; rw [add_sub_cancel_right]
  have h2 : ∀ y ∈ resetNb C₁ τ (coordChart o t' z), q' y = (fun y => q (y - dv H.L t t')) y := fun y hy => by
    obtain ⟨x, rfl⟩ := exists_shift (dv H.L t t') y
    obtain ⟨v, hv, rfl⟩ := hin x ((hNb _).1 hy)
    rw [h1]
    exact (hq _ _ ⟨v, hv, rfl, (chart_dv o t t' v).symm⟩).symm
  have hs : ∀ e, ShF (dv H.L t t') (recEnv τ e q).site (recEnv τ e fun y => q (y - dv H.L t t')).site := fun e x =>
    congrArg SRec.site (h1 x)
  rw [hOK.sub _ _ _ h2, hOK.val _ _ _ h2, chart_dv o t t' z]
  constructor
  · funext K
    exact (resetCuts_shift (hs 0) rfl kf C₁ c_r (coordChart o t z)).symm
  · funext e
    exact (storedReset_shift (hs e) rfl rfl (fun x => l1B_shift _ x _) _ (coordChart o t z)).symm

end Reset

end

end Anderson3D.PrefixRule
