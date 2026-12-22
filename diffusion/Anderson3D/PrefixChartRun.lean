import Anderson3D.PrefixChart
import Anderson3D.GapLocRun
import Anderson3D.GapASchedGrid

/-!
# The stored run in two charts

The statements of `PrefixChart` for the definitions of the stored run themselves (`tileLayer`, `sweepPre`,
`resetLayer`, `clearLayer`, `stagePair`, `runPair`), on two tori `H.L`, `H'.L` with samples `ω`, `ω'`.

* `tilePatch`: the tiles are a `PatchFamily`: tile `k` writes `Q_test`, reads its box.
* `sweep_perm_colour`: the order of the tiles inside a colour does not change the sweep.
* `TileMatch`, `ColourMatch`: what the two tilings must satisfy.  The decision types differ
  (`TileDecision sch k`, `TileDecision sch' k'`); only the written records are compared.
* `ChartMap`: a map on pairs (cuts, records) which carries agreement on the ball of radius `r + a` to the
  ball of radius `r`.  Read radii add up under composition (`ChartMap.comp`).
* `chartMap_sweep`, `chartMap_reset`, `chartMap_clear`, `chartMap_stage`, `runPair_chart`: the whole run.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixTree

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset Anderson3D.GapA.Exec
  Anderson3D.GapLoc Anderson3D.GapA.Sched

/-! ## 1. Tiles are patches -/

/-- Cuts and records of one site. -/
def pairEv {X R : Type} (p : (X → Finset ℝ) × (ℝ → X → R)) (x : X) : Finset ℝ × (ℝ → R) :=
  (p.1 x, fun E => p.2 E x)

section Tile

variable {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s}
  {P' : ScaleParams} {H' : HorizonConfig P'} {Ω' : Type} {s' : ℕ} {sch' : SweepSchedule P' H' Ω' s'}

/-- **What two tiles must satisfy**: matched boxes, equal cuts, equal written records. -/
structure TileMatch (D : SweepLoc sch) (D' : SweepLoc sch') (ω : Ω) (ω' : Ω')
    (S : Torus3D H.L → Torus3D H'.L → Prop) (k : Fin sch.nT) (k' : Fin sch'.nT) : Prop where
  box : SetMatch S (D.B k) (D'.B k')
  tsub : ∀ r r', RecMatch S Eq r r' → D.tsub k r = D'.tsub k' r'
  res : ∀ r r', RecMatch S Eq r r' → ∀ e x x', S x x' → x ∈ (sch.cfg k).Q_test →
    x' ∈ (sch'.cfg k').Q_test → (tileRes D k ω r e).2 x = (tileRes D' k' ω' r' e).2 x'

/-- Matched tiles are matched steps, on their tested regions. -/
theorem TileMatch.step {D : SweepLoc sch} {D' : SweepLoc sch'} {ω : Ω} {ω' : Ω'}
    {S : Torus3D H.L → Torus3D H'.L → Prop} {k : Fin sch.nT} {k' : Fin sch'.nT}
    (h : TileMatch D D' ω ω' S k k') :
    StepMatch (tileLayer D k) (tileLayer D' k') ω ω' Eq S (fun c c' => c = D.anc k ∧ c' = D'.anc k')
      (fun x x' => S x x' ∧ x ∈ (sch.cfg k).Q_test ∧ x' ∈ (sch'.cfg k').Q_test)
      (fun _ _ d d' => ∀ x x', S x x' → x ∈ (sch.cfg k).Q_test → x' ∈ (sch'.cfg k').Q_test →
        d.2 x = d'.2 x') where
  nb := by
    rintro c c' ⟨rfl, rfl⟩
    change SetMatch S (if D.anc k = D.anc k then D.B k else _) (if D'.anc k' = D'.anc k' then D'.B k' else _)
    rw [ite_eq_left rfl, ite_eq_left rfl]; exact h.box
  sub := by
    rintro c c' ⟨rfl, rfl⟩ r r' hr K
    change (if D.anc k = D.anc k then D.tsub k r K else ∅) =
      if D'.anc k' = D'.anc k' then D'.tsub k' r' K else ∅
    rw [ite_eq_left rfl, ite_eq_left rfl, h.tsub r r' hr]
  dec := by
    rintro c c' ⟨rfl, rfl⟩ r r' hr K e x x' hx h1 h2
    change ((if D.anc k = D.anc k then tileRes D k ω r e else (⟨false, none⟩, fun _ => voidRec)) :
        TileDecision sch k × (Torus3D H.L → SRec)).2 x =
      ((if D'.anc k' = D'.anc k' then tileRes D' k' ω' r' e else (⟨false, none⟩, fun _ => voidRec)) :
        TileDecision sch' k' × (Torus3D H'.L → SRec)).2 x'
    rw [ite_eq_left rfl, ite_eq_left rfl]; exact h.res r r' hr e x x' hx h1 h2
  nb' := by
    rintro x x' ⟨-, h1, h2⟩
    change SetMatch _ (if x ∈ (sch.cfg k).Q_test then {D.anc k} else {x})
      (if x' ∈ (sch'.cfg k').Q_test then {D'.anc k'} else {x'})
    rw [ite_eq_left h1, ite_eq_left h2]
    exact ⟨fun y hy => ⟨_, Finset.mem_singleton_self _, Finset.mem_singleton.mp hy, rfl⟩,
      fun y hy => ⟨_, Finset.mem_singleton_self _, rfl, Finset.mem_singleton.mp hy⟩⟩
  out := by
    rintro x x' ⟨h0, h1, h2⟩ r r' d d' - hd
    change (if x ∈ (sch.cfg k).Q_test then (d (D.anc k)).2 x else r x) =
      if x' ∈ (sch'.cfg k').Q_test then (d' (D'.anc k')).2 x' else r' x'
    rw [ite_eq_left h1, ite_eq_left h2]
    exact hd _ _ ⟨rfl, rfl⟩ x x' h0 h1 h2

/-- A tile matches itself, on its own box. -/
lemma TileMatch.refl {D : SweepLoc sch} (hD : SweepLocOK D) (ω : Ω) (k : Fin sch.nT) :
    TileMatch D D ω ω (fun x x' => x = x' ∧ x ∈ D.B k) k k where
  box := ⟨fun y hy => ⟨y, hy, rfl, hy⟩, fun y hy => ⟨y, hy, rfl, hy⟩⟩
  tsub := fun r r' h => hD.tsub k r r' fun y hy => h y y ⟨rfl, hy⟩
  res := by
    rintro r r' h e x _ ⟨rfl, -⟩ - -
    rw [tileRes_congr D k ω (fun y hy => h y y ⟨rfl, hy⟩) e]

/-- **The tiles are patches**: tile `k` changes `Q_test` only and reads its box only. -/
theorem tilePatch {D : SweepLoc sch} (hD : SweepLocOK D) (hanc : ∀ k, D.anc k ∈ (sch.cfg k).Q_test)
    (u v : ℝ) (ω : Ω) : PatchFamily pairEv (fun k p => stepPair (tileLayer D k) u v ω p)
      (fun k => {x | x ∈ (sch.cfg k).Q_test}) (fun k => {x | x ∈ D.B k}) where
  sub := fun k _ hx => (hD.box k).test hx
  outside := by
    intro k p x hx
    replace hx : x ∉ (sch.cfg k).Q_test := hx
    have hxa : x ≠ D.anc k := fun h => hx (h ▸ hanc k)
    have hnb : (tileLayer D k).nb x = {x} := ite_eq_right hxa
    have hnb' : (tileLayer D k).nb' x = {x} := ite_eq_right hx
    refine Prod.ext ?_ (funext fun E => ite_eq_right hx)
    change stepCuts (tileLayer D k) ω p.1 p.2 x = p.1 x
    unfold stepCuts
    rw [hnb', Finset.singleton_biUnion]
    unfold ancCuts
    rw [hnb, Finset.singleton_biUnion]
    have hsub : ∀ r K, (tileLayer D k).sub x ω r K = ∅ := fun r K => ite_eq_right hxa
    simp only [hsub, Finset.filter_empty]
    ext a; simp
  inside := by
    intro k p p' h x hx
    have hp : PairMatch (fun x x' => x = x' ∧ x ∈ D.B k) Eq p p' := by
      rintro y _ ⟨rfl, hy⟩
      exact ⟨congrArg Prod.fst (h y hy), fun E => congrFun (congrArg Prod.snd (h y hy)) E⟩
    obtain ⟨h1, h2⟩ := (TileMatch.refl hD ω k).step.stepPair hp u v x x ⟨⟨rfl, (hD.box k).test hx⟩, hx, hx⟩
    exact Prod.ext h1 (funext h2)

/-- **The order inside a colour is irrelevant** for the result of the tiles of that colour. -/
theorem sweep_perm_colour {D : SweepLoc sch} (hD : SweepLocOK D)
    (hanc : ∀ k, D.anc k ∈ (sch.cfg k).Q_test) (u v : ℝ) (ω : Ω) {ks ks' : List (Fin sch.nT)}
    (hp : ks.Perm ks') (hnd : ks.Nodup) (hdis : ∀ j ∈ ks, ∀ k ∈ ks, j ≠ k → Disjoint (D.B j) (D.B k))
    (p : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)) :
    ks.foldl (fun p k => stepPair (tileLayer D k) u v ω p) p =
      ks'.foldl (fun p k => stepPair (tileLayer D k) u v ω p) p := by
  have h := (tilePatch hD hanc u v ω).foldl_perm hp hnd (fun j hj k hk hjk =>
    Set.disjoint_left.mpr fun x hx hx' => Finset.disjoint_left.mp (hdis j hj k hk hjk) hx hx') p
  refine Prod.ext (funext fun x => congrArg Prod.fst (h x)) (funext fun E => funext fun x => ?_)
  exact congrFun (congrArg Prod.snd (h x)) E

/-! ## 2. One colour in two tilings -/

/-- **What the tiles of two lists must satisfy** to carry agreement on `S` to agreement on `S₁`. -/
def ColourMatch (D : SweepLoc sch) (D' : SweepLoc sch') (ω : Ω) (ω' : Ω') (ks : List (Fin sch.nT))
    (ks' : List (Fin sch'.nT)) (S S₁ : Torus3D H.L → Torus3D H'.L → Prop) : Prop :=
  ∀ x x', S₁ x x' → S x x' ∧
    ((∃ k ∈ ks, ∃ k' ∈ ks', x ∈ (sch.cfg k).Q_test ∧ x' ∈ (sch'.cfg k').Q_test ∧
        TileMatch D D' ω ω' S k k') ∨
      ((∀ k ∈ ks, x ∉ (sch.cfg k).Q_test) ∧ ∀ k' ∈ ks', x' ∉ (sch'.cfg k').Q_test))

/-- **One colour.** -/
theorem colour_match {D : SweepLoc sch} {D' : SweepLoc sch'} (hD : SweepLocOK D) (hD' : SweepLocOK D')
    (hanc : ∀ k, D.anc k ∈ (sch.cfg k).Q_test) (hanc' : ∀ k, D'.anc k ∈ (sch'.cfg k).Q_test) (u v : ℝ)
    {ω : Ω} {ω' : Ω'} {ks : List (Fin sch.nT)} {ks' : List (Fin sch'.nT)} (hnd : ks.Nodup) (hnd' : ks'.Nodup)
    (hdis : ∀ j ∈ ks, ∀ k ∈ ks, j ≠ k → Disjoint (D.B j) (D.B k))
    (hdis' : ∀ j ∈ ks', ∀ k ∈ ks', j ≠ k → Disjoint (D'.B j) (D'.B k))
    {S S₁ : Torus3D H.L → Torus3D H'.L → Prop} (hm : ColourMatch D D' ω ω' ks ks' S S₁)
    {p : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)}
    {p' : (Torus3D H'.L → Finset ℝ) × (ℝ → Torus3D H'.L → SRec)} (hp : PairMatch S Eq p p') :
    PairMatch S₁ Eq (ks.foldl (fun p k => stepPair (tileLayer D k) u v ω p) p)
      (ks'.foldl (fun p k => stepPair (tileLayer D' k) u v ω' p) p') := by
  have hev : ∀ x x', S x x' → pairEv p x = pairEv p' x' := fun x x' hx =>
    Prod.ext (hp x x' hx).1 (funext (hp x x' hx).2)
  have h := foldl_match (tilePatch hD hanc u v ω) (tilePatch hD' hanc' u v ω') hnd hnd'
    (fun j hj k hk hjk => Set.disjoint_left.mpr fun x hx hx' =>
      Finset.disjoint_left.mp (hdis j hj k hk hjk) hx hx')
    (fun j hj k hk hjk => Set.disjoint_left.mpr fun x hx hx' =>
      Finset.disjoint_left.mp (hdis' j hj k hk hjk) hx hx')
    (S := S) (S₁ := S₁) (ρ := Eq) (s := p) (s' := p') hev fun x x' hx => by
      obtain ⟨h0, ⟨k, hk, k', hk', h1, h2, h3⟩ | ⟨h1, h2⟩⟩ := hm x x' hx
      · obtain ⟨e1, e2⟩ := h3.step.stepPair hp u v x x' ⟨h0, h1, h2⟩
        exact Or.inl ⟨k, hk, k', hk', h1, h2, Prod.ext e1 (funext e2)⟩
      · exact Or.inr ⟨h1, h2, h0⟩
  intro x x' hx
  exact ⟨congrArg Prod.fst (h x x' hx), fun E => congrFun (congrArg Prod.snd (h x x' hx)) E⟩

end Tile

/-! ## 3. Maps with a read radius -/

section ChartMap

variable {X X' R R' Z : Type} {e : Z → X} {e' : Z → X'} {d : Z → Z → ℕ} {z₀ : Z} {N : ℕ}
  {ρ : R → R' → Prop}

/-- A pair of maps on (cuts, records) with read radius `a`: agreement on the ball of radius `r + a` gives
agreement on the ball of radius `r`, for `r + a ≤ N`. -/
def ChartMap (ρ : R → R' → Prop) (e : Z → X) (e' : Z → X') (d : Z → Z → ℕ) (z₀ : Z) (N a : ℕ)
    (T : (X → Finset ℝ) × (ℝ → X → R) → (X → Finset ℝ) × (ℝ → X → R))
    (T' : (X' → Finset ℝ) × (ℝ → X' → R') → (X' → Finset ℝ) × (ℝ → X' → R')) : Prop :=
  ∀ r, r + a ≤ N → ∀ p p', PairMatch (chartRel e e' (zball d z₀ (r + a))) ρ p p' →
    PairMatch (chartRel e e' (zball d z₀ r)) ρ (T p) (T' p')

lemma ChartMap.id : ChartMap ρ e e' d z₀ N 0 (fun p => p) fun p => p := fun _ _ _ _ h => h

/-- **Read radii add up.** -/
theorem ChartMap.comp {a b : ℕ} {T T₂ : (X → Finset ℝ) × (ℝ → X → R) → (X → Finset ℝ) × (ℝ → X → R)}
    {T' T₂' : (X' → Finset ℝ) × (ℝ → X' → R') → (X' → Finset ℝ) × (ℝ → X' → R')}
    (h : ChartMap ρ e e' d z₀ N a T T') (h₂ : ChartMap ρ e e' d z₀ N b T₂ T₂') :
    ChartMap ρ e e' d z₀ N (a + b) (fun p => T₂ (T p)) fun p => T₂' (T' p) := fun r hr p p' hp =>
  h₂ r (by omega) _ _ (h (r + b) (by omega) p p' (by rwa [Nat.add_assoc, Nat.add_comm b a]))

lemma ChartMap.mono {a b : ℕ} (hab : a ≤ b)
    {T : (X → Finset ℝ) × (ℝ → X → R) → (X → Finset ℝ) × (ℝ → X → R)}
    {T' : (X' → Finset ℝ) × (ℝ → X' → R') → (X' → Finset ℝ) × (ℝ → X' → R')}
    (h : ChartMap ρ e e' d z₀ N a T T') : ChartMap ρ e e' d z₀ N b T T' := by
  refine fun r hr p p' hp => h r (by omega) p p' (hp.mono ?_)
  rintro x x' ⟨z, hz, h1, h2⟩
  exact ⟨z, le_trans (show d z₀ z ≤ r + a from hz) (by omega), h1, h2⟩

lemma ChartStep.chartMap [DecidableEq X] [DecidableEq X'] {Ω Ω' : Type} {L : LayerStep Ω X R}
    {L' : LayerStep Ω' X' R'} {ω : Ω} {ω' : Ω'} {a : ℕ} (h : ChartStep L L' ω ω' ρ e e' d z₀ a N)
    (u v : ℝ) : ChartMap ρ e e' d z₀ N a (stepPair L u v ω) (stepPair L' u v ω') := fun r hr p p' hp => by
  obtain ⟨A, rd, hs⟩ := h r hr
  exact hs.stepPair hp u v

/-- Finitely many maps in a row, indexed by the same list. -/
theorem ChartMap.foldl {K : Type} {T : K → (X → Finset ℝ) × (ℝ → X → R) → (X → Finset ℝ) × (ℝ → X → R)}
    {T' : K → (X' → Finset ℝ) × (ℝ → X' → R') → (X' → Finset ℝ) × (ℝ → X' → R')} {a : ℕ}
    (h : ∀ k, ChartMap ρ e e' d z₀ N a (T k) (T' k)) : ∀ ks : List K,
      ChartMap ρ e e' d z₀ N (ks.length * a) (fun p => ks.foldl (fun p k => T k p) p)
        fun p => ks.foldl (fun p k => T' k p) p
  | [] => by simpa using ChartMap.id
  | k :: ks => by
    have h1 := (h k).comp (ChartMap.foldl h ks)
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact h1

end ChartMap

/-! ## 4. The sweep -/

section Sweep

variable {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s}
  {P' : ScaleParams} {H' : HorizonConfig P'} {Ω' : Type} {s' : ℕ} {sch' : SweepSchedule P' H' Ω' s'}
  {Z : Type} {e : Z → Torus3D H.L} {e' : Z → Torus3D H'.L} {d : Z → Z → ℕ} {z₀ : Z} {N : ℕ}

/-- **The tilings match in the chart**, for the tiles of colour `c`, with read radius `a`. -/
def TilingChart (D : SweepLoc sch) (D' : SweepLoc sch') (ω : Ω) (ω' : Ω') {n : ℕ} (col : Fin sch.nT → Fin n)
    (col' : Fin sch'.nT → Fin n) (e : Z → Torus3D H.L) (e' : Z → Torus3D H'.L) (d : Z → Z → ℕ) (z₀ : Z)
    (N a : ℕ) : Prop :=
  ∀ r, r + a ≤ N → ∀ z, d z₀ z ≤ r →
    (∀ k, e z ∈ (sch.cfg k).Q_test → ∃ k', col' k' = col k ∧ e' z ∈ (sch'.cfg k').Q_test ∧
      TileMatch D D' ω ω' (chartRel e e' (zball d z₀ (r + a))) k k') ∧
    (∀ k', e' z ∈ (sch'.cfg k').Q_test → ∃ k, col k = col' k' ∧ e z ∈ (sch.cfg k).Q_test)

/-- **The whole sweep**: read radius `n a` for `n` colours, whatever the numbers of tiles. -/
theorem chartMap_sweep {D : SweepLoc sch} {D' : SweepLoc sch'} (hD : SweepLocOK D) (hD' : SweepLocOK D')
    (hanc : ∀ k, D.anc k ∈ (sch.cfg k).Q_test) (hanc' : ∀ k, D'.anc k ∈ (sch'.cfg k).Q_test) (u v : ℝ)
    {ω : Ω} {ω' : Ω'} {n : ℕ} {col : Fin sch.nT → Fin n} {col' : Fin sch'.nT → Fin n}
    (ho : sch.order = colourOrder col) (ho' : sch'.order = colourOrder col')
    (hdis : ∀ j k, j ≠ k → col j = col k → Disjoint (D.B j) (D.B k))
    (hdis' : ∀ j k, j ≠ k → col' j = col' k → Disjoint (D'.B j) (D'.B k)) {a : ℕ}
    (hT : TilingChart D D' ω ω' col col' e e' d z₀ N a) :
    ChartMap Eq e e' d z₀ N (n * a) (fun p => sweepPre D u v ω p sch.order.length)
      fun p => sweepPre D' u v ω' p sch'.order.length := by
  have hmem : ∀ {n m : ℕ} {col : Fin n → Fin m} {c : Fin m} {k : Fin n},
      k ∈ (List.finRange n).filter (fun k => col k = c) → col k = c := fun hk => by
    simpa using (List.mem_filter.mp hk).2
  have h1 : ∀ c : Fin n, ChartMap Eq e e' d z₀ N a
      (fun p => ((List.finRange sch.nT).filter fun k => col k = c).foldl
        (fun p k => stepPair (tileLayer D k) u v ω p) p)
      fun p => ((List.finRange sch'.nT).filter fun k => col' k = c).foldl
        (fun p k => stepPair (tileLayer D' k) u v ω' p) p := by
    intro c r hr p p' hp
    refine colour_match hD hD' hanc hanc' u v ((List.nodup_finRange _).filter _)
      ((List.nodup_finRange _).filter _)
      (fun j hj k hk hjk => hdis j k hjk ((hmem hj).trans (hmem hk).symm))
      (fun j hj k hk hjk => hdis' j k hjk ((hmem hj).trans (hmem hk).symm)) ?_ hp
    rintro x x' ⟨z, hz, rfl, rfl⟩
    obtain ⟨t1, t2⟩ := hT r hr z hz
    refine ⟨⟨z, le_trans (show d z₀ z ≤ r from hz) (Nat.le_add_right _ _), rfl, rfl⟩, ?_⟩
    by_cases hx : ∃ k, col k = c ∧ e z ∈ (sch.cfg k).Q_test
    · obtain ⟨k, hkc, hk⟩ := hx
      obtain ⟨k', hkk, hk', hm⟩ := t1 k hk
      exact Or.inl ⟨k, by simp [hkc], k', by simp [hkk, hkc], hk, hk', hm⟩
    · refine Or.inr ⟨fun k hk hxk => hx ⟨k, hmem hk, hxk⟩, fun k' hk' hxk => ?_⟩
      obtain ⟨k, hkk, hk⟩ := t2 k' hxk
      exact hx ⟨k, hkk.trans (hmem hk'), hk⟩
  have h2 := ChartMap.foldl h1 (List.finRange n)
  rw [List.length_finRange] at h2
  unfold sweepPre
  rw [List.take_length, List.take_length, ho, ho']
  unfold colourOrder
  simp only [List.foldl_flatMap]
  exact h2

end Sweep

/-! ## 5. Resets, clearing, stages, run -/

section Resets

variable {Ω Ω' X X' Z : Type} {e : Z → X} {e' : Z → X'} {d : Z → Z → ℕ} {z₀ : Z} {N : ℕ}

/-- **What two stored resets must satisfy.** -/
def ResetChart (Q : ResetLoc X) (Q' : ResetLoc X') (e : Z → X) (e' : Z → X') (d : Z → Z → ℕ) (z₀ : Z)
    (N a : ℕ) : Prop :=
  ∀ r, r + a ≤ N → ∀ z, d z₀ z ≤ r →
    SetMatch (chartRel e e' (zball d z₀ (r + a))) (Q.Nb (e z)) (Q'.Nb (e' z)) ∧
    ∀ q q', RecMatch (chartRel e e' (zball d z₀ (r + a))) Eq q q' →
      Q.sub (e z) q = Q'.sub (e' z) q' ∧ Q.val (e z) q = Q'.val (e' z) q'

theorem chartMap_reset [DecidableEq X] [DecidableEq X'] {Q : ResetLoc X} {Q' : ResetLoc X'} {a : ℕ}
    (h : ResetChart Q Q' e e' d z₀ N a) (f : SRec → SRec) (u v : ℝ) (ω : Ω) (ω' : Ω') :
    ChartMap Eq e e' d z₀ N a (stepPair (Q.layer Ω f) u v ω) (stepPair (Q'.layer Ω' f) u v ω') := by
  refine ChartStep.chartMap (fun r hr => ⟨chartRel e e' (zball d z₀ r), fun _ _ => Eq, ?_⟩) u v
  have hf : ∀ {q : X → SRec} {q' : X' → SRec}, RecMatch (chartRel e e' (zball d z₀ (r + a))) Eq q q' →
      RecMatch (chartRel e e' (zball d z₀ (r + a))) Eq (fun y => f (q y)) fun y => f (q' y) :=
    fun hq y y' hy => congrArg f (hq y y' hy)
  constructor
  · rintro _ _ ⟨z, hz, rfl, rfl⟩
    exact (h r hr z hz).1
  · rintro _ _ ⟨z, hz, rfl, rfl⟩ q q' hq K
    exact congrFun ((h r hr z hz).2 _ _ (hf hq)).1 K
  · rintro _ _ ⟨z, hz, rfl, rfl⟩ q q' hq K E
    exact congrFun ((h r hr z hz).2 _ _ (hf hq)).2 E
  · rintro x x' hx
    exact ⟨fun y hy => ⟨x', Finset.mem_singleton_self _, Finset.mem_singleton.mp hy ▸ hx⟩,
      fun y hy => ⟨x, Finset.mem_singleton_self _, Finset.mem_singleton.mp hy ▸ hx⟩⟩
  · rintro x x' hx q q' g g' hq hg
    obtain ⟨z, hz, rfl, rfl⟩ := hx
    change putR (f (q (e z))) (g (e z)) = putR (f (q' (e' z))) (g' (e' z))
    rw [hq (e z) (e' z) ⟨z, le_trans (show d z₀ z ≤ r from hz) (Nat.le_add_right _ _), rfl, rfl⟩,
      hg _ _ ⟨z, hz, rfl, rfl⟩]

/-- **What two clearing steps must satisfy.**  `M`: matched anchors; a decision is a pair of sets of sites,
compared through the chart. -/
def ClearChart (Q : ClearLoc Ω X) (Q' : ClearLoc Ω' X') (ω : Ω) (ω' : Ω') (e : Z → X) (e' : Z → X')
    (d : Z → Z → ℕ) (z₀ : Z) (N a : ℕ) : Prop :=
  Q.σ = Q'.σ ∧ ∀ r, r + a ≤ N → ∃ M : X → X' → Prop,
    (∀ z, d z₀ z ≤ r → SetMatch M (Q.nb' (e z)) (Q'.nb' (e' z)) ∧ Q.η ω (e z) = Q'.η ω' (e' z)) ∧
    ∀ c c', M c c' → SetMatch (chartRel e e' (zball d z₀ (r + a))) (Q.Nb c) (Q'.Nb c') ∧
      ∀ q q', RecMatch (chartRel e e' (zball d z₀ (r + a))) Eq q q' →
        Q.sub c ω q = Q'.sub c' ω' q' ∧ ∀ K E, ∀ z, d z₀ z ≤ r →
          (e z ∈ (Q.dec c ω q K E).1 ↔ e' z ∈ (Q'.dec c' ω' q' K E).1) ∧
          (e z ∈ (Q.dec c ω q K E).2 ↔ e' z ∈ (Q'.dec c' ω' q' K E).2)

theorem chartMap_clear [DecidableEq X] [DecidableEq X'] {Q : ClearLoc Ω X} {Q' : ClearLoc Ω' X'} {ω : Ω}
    {ω' : Ω'} {a : ℕ} (h : ClearChart Q Q' ω ω' e e' d z₀ N a) (u v : ℝ) :
    ChartMap Eq e e' d z₀ N a (stepPair (clearLayer Q) u v ω) (stepPair (clearLayer Q') u v ω') := by
  refine ChartStep.chartMap (fun r hr => ?_) u v
  obtain ⟨M, h1, h2⟩ := h.2 r hr
  refine ⟨M, fun _ _ (g : Finset X × Finset X) (g' : Finset X' × Finset X') => ∀ z, d z₀ z ≤ r →
    (e z ∈ g.1 ↔ e' z ∈ g'.1) ∧ (e z ∈ g.2 ↔ e' z ∈ g'.2), ?_⟩
  constructor
  · exact fun c c' hc => (h2 c c' hc).1
  · exact fun c c' hc q q' hq K => congrFun ((h2 c c' hc).2 q q' hq).1 K
  · exact fun c c' hc q q' hq K E => ((h2 c c' hc).2 q q' hq).2 K E
  · rintro _ _ ⟨z, hz, rfl, rfl⟩
    exact (h1 z hz).1
  · rintro _ _ ⟨z, hz, rfl, rfl⟩ q q' g g' hq hg
    obtain ⟨hn, hη⟩ := h1 z hz
    have key : ∀ (p : Finset X × Finset X → Finset X) (p' : Finset X' × Finset X' → Finset X'),
        (∀ c c', M c c' → (e z ∈ p (g c) ↔ e' z ∈ p' (g' c'))) →
        (∃ c ∈ Q.nb' (e z), e z ∈ p (g c)) = ∃ c ∈ Q'.nb' (e' z), e' z ∈ p' (g' c) := by
      refine fun p p' hpp => propext ⟨?_, ?_⟩
      · rintro ⟨c, hc, hx⟩
        obtain ⟨c', hc', hM⟩ := hn.1 c hc
        exact ⟨c', hc', (hpp c c' hM).mp hx⟩
      · rintro ⟨c', hc', hx⟩
        obtain ⟨c, hc, hM⟩ := hn.2 c' hc'
        exact ⟨c, hc, (hpp c c' hM).mpr hx⟩
    change commitRec Q.σ (Q.η ω (e z)) (∃ c ∈ Q.nb' (e z), e z ∈ (g c).1)
        (∃ c ∈ Q.nb' (e z), e z ∈ (g c).2) (q (e z)) =
      commitRec Q'.σ (Q'.η ω' (e' z)) (∃ c ∈ Q'.nb' (e' z), e' z ∈ (g' c).1)
        (∃ c ∈ Q'.nb' (e' z), e' z ∈ (g' c).2) (q' (e' z))
    rw [h.1, hη, key Prod.fst Prod.fst fun c c' hM => (hg c c' hM z hz).1,
      key Prod.snd Prod.snd fun c c' hM => (hg c c' hM z hz).2,
      hq (e z) (e' z) ⟨z, le_trans (show d z₀ z ≤ r from hz) (Nat.le_add_right _ _), rfl, rfl⟩]

end Resets

section Run

variable {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {P' : ScaleParams} {H' : HorizonConfig P'}
  {Ω' : Type} {sch : (s : Fin H.m) → SweepSchedule P H Ω s.val}
  {sch' : (s : Fin H'.m) → SweepSchedule P' H' Ω' s.val} {D : RunLoc sch} {D' : RunLoc sch'} {u v : ℝ}
  {Z : Type} {e : Z → Torus3D H.L} {e' : Z → Torus3D H'.L} {d : Z → Z → ℕ} {z₀ : Z} {N : ℕ}

/-- **What one stage must satisfy**, on the two tori: `n` colours with read radius `a`, resets with read
radii `b₁`, `b₂`, clearing with read radius `c`. -/
structure StageChart (D : RunLoc sch) (D' : RunLoc sch') (ω : Ω) (ω' : Ω') (e : Z → Torus3D H.L)
    (e' : Z → Torus3D H'.L) (d : Z → Z → ℕ) (z₀ : Z) (N : ℕ) (s : Fin H.m) (s' : Fin H'.m)
    (n a b₁ c b₂ : ℕ) : Prop where
  anc : ∀ k, (D.sweep s).anc k ∈ ((sch s).cfg k).Q_test
  anc' : ∀ k, (D'.sweep s').anc k ∈ ((sch' s').cfg k).Q_test
  tiles : ∃ (col : Fin (sch s).nT → Fin n) (col' : Fin (sch' s').nT → Fin n),
    (sch s).order = colourOrder col ∧ (sch' s').order = colourOrder col' ∧
    (∀ j k, j ≠ k → col j = col k → Disjoint ((D.sweep s).B j) ((D.sweep s).B k)) ∧
    (∀ j k, j ≠ k → col' j = col' k → Disjoint ((D'.sweep s').B j) ((D'.sweep s').B k)) ∧
    TilingChart (D.sweep s) (D'.sweep s') ω ω' col col' e e' d z₀ N a
  reset1 : ResetChart (D.reset1 s) (D'.reset1 s') e e' d z₀ N b₁
  clear : ClearChart (D.clear s) (D'.clear s') ω ω' e e' d z₀ N c
  reset2 : ResetChart (D.reset2 s) (D'.reset2 s') e e' d z₀ N b₂
  last : s.val + 1 ≤ H.J_clear ↔ s'.val + 1 ≤ H'.J_clear

/-- **One stage of the stored run in two charts.** -/
theorem chartMap_stage (hD : RunLocOK D u v) (hD' : RunLocOK D' u v) {ω : Ω} {ω' : Ω'} {s : Fin H.m}
    {s' : Fin H'.m} {n a b₁ c b₂ : ℕ} (h : StageChart D D' ω ω' e e' d z₀ N s s' n a b₁ c b₂) :
    ChartMap Eq e e' d z₀ N (n * a + b₁ + c + b₂) (stagePair D u v ω s) (stagePair D' u v ω' s') := by
  obtain ⟨col, col', h1, h2, h3, h4, h5⟩ := h.tiles
  have hmid : ChartMap Eq e e' d z₀ N (n * a + b₁) (midPair D u v ω s) (midPair D' u v ω' s') :=
    (chartMap_sweep (hD.sweep s) (hD'.sweep s') h.anc h.anc' u v h1 h2 h3 h4 h5).comp
      (chartMap_reset h.reset1 promote u v ω ω')
  unfold stagePair
  by_cases hs : s.val + 1 ≤ H.J_clear
  · simp only [ite_eq_left hs, ite_eq_left (h.last.mp hs)]
    exact (hmid.comp (chartMap_clear h.clear u v)).comp (chartMap_reset h.reset2 id u v ω ω')
  · simp only [ite_eq_right hs, ite_eq_right fun hs' => hs (h.last.mpr hs')]
    exact hmid.mono (by omega)

/-- **The stored run in two charts.**  If the tables of stage `0` agree and stages `0, …, j-1` match with
read radii `a i`, then after `j` stages cuts and records agree on the ball of radius `r`, for every `r` with
`r + ∑ a i ≤ N`. -/
theorem runPair_chart (hD : RunLocOK D u v) (hD' : RunLocOK D' u v) {ω : Ω} {ω' : Ω'} {j : ℕ} (hj : j ≤ H.m)
    (hj' : j ≤ H'.m) {n a b₁ c b₂ : ℕ → ℕ} (hC : D.C0 = D'.C0)
    (h0 : ∀ E z, d z₀ z ≤ N → eraseExact (D.r0 E (e z)) = eraseExact (D'.r0 E (e' z)))
    (h : ∀ i (hi : i < j), StageChart D D' ω ω' e e' d z₀ N ⟨i, hi.trans_le hj⟩ ⟨i, hi.trans_le hj'⟩
      (n i) (a i) (b₁ i) (c i) (b₂ i)) :
    ∀ i ≤ j, ∀ r, r + ∑ l ∈ Finset.range i, (n l * a l + b₁ l + c l + b₂ l) ≤ N →
      PairMatch (chartRel e e' (zball d z₀ r)) Eq (runPair D u v ω i) (runPair D' u v ω' i) := by
  intro i
  induction i with
  | zero =>
    rintro - r hr x x' ⟨z, hz, rfl, rfl⟩
    rw [Finset.sum_range_zero, Nat.add_zero] at hr
    refine ⟨hC, fun E => ?_⟩
    change SRec.mk (eraseExact (D.r0 E (e z))) 1 false = SRec.mk (eraseExact (D'.r0 E (e' z))) 1 false
    rw [h0 E z (le_trans (show d z₀ z ≤ r from hz) hr)]
  | succ i ih =>
    intro hi r hr
    rw [Finset.sum_range_succ] at hr
    have h1 := runPair_succ D u v ω ⟨i, by omega⟩
    have h2 := runPair_succ D' u v ω' ⟨i, by omega⟩
    dsimp only at h1 h2
    rw [h1, h2]
    exact chartMap_stage hD hD' (h i hi) r (by omega) _ _ (ih (by omega) _ (by omega))

end Run

end Anderson3D.PrefixTree
