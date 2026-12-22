import Anderson3D.GapCGlueOrd

/-!
# Part C glue: locality of the stored run in the sample, and the support of `ordFail`

`suppBall y R`: the coordinates attached to the sites within `R` of `y`.

* `sweepPre_loc`: inside a sweep the domain of a node grows by one box diameter per colour, because the
  box of a tile does not meet the tested regions of the other tiles of its colour (`SwGeom`).
* `runPair_loc`, `midPair_loc`: cuts and records at every stage boundary and after the first reset
  depend only on `suppBall x (runRad …)`; the radii are given by a recursion over the stages.
* `ordFail_supp`: the support clause of the sweep contract for `ordFail`.
-/

namespace Anderson3D.GapCGlue

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. Balls of coordinates -/

section Ball

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]

/-- Coordinates attached to the sites within `R` of `y`. -/
def suppBall (pSite : PrivCoord → Torus3D H.L) (y : Torus3D H.L) (R : ℝ) :
    Finset (FullCoord H.L H.m PrivCoord) :=
  fullSpatialSupport (m := H.m) pSite
    (Finset.univ.filter fun u : Torus3D H.L => (ResetGeom.torusL1Dist H.L y u : ℝ) ≤ R)

lemma fullSpatialSupport_sub (pSite : PrivCoord → Torus3D H.L) {S S' : Finset (Torus3D H.L)}
    (h : S ⊆ S') : fullSpatialSupport (m := H.m) pSite S ⊆ fullSpatialSupport (m := H.m) pSite S' := by
  unfold fullSpatialSupport
  exact Finset.union_subset_union (Finset.union_subset_union (Finset.image_subset_image h)
    (Finset.image_subset_image (Finset.product_subset_product_left h)))
    (Finset.image_subset_image fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      h (Finset.mem_filter.1 hc).2⟩)

lemma suppBall_sub (pSite : PrivCoord → Torus3D H.L) {x y : Torus3D H.L} {r R d : ℝ}
    (hd : (ResetGeom.torusL1Dist H.L y x : ℝ) ≤ d) (h : d + r ≤ R) :
    suppBall pSite x r ⊆ suppBall pSite y R := by
  refine fullSpatialSupport_sub pSite fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  have h1 := (Finset.mem_filter.1 hu).2
  have h2 : (ResetGeom.torusL1Dist H.L y u : ℝ) ≤
      ResetGeom.torusL1Dist H.L y x + ResetGeom.torusL1Dist H.L x u := by
    exact_mod_cast ResetGeom.torusL1Dist_triangle H.L y x u
  linarith

lemma supp_sub_ball (pSite : PrivCoord → Torus3D H.L) {S : Finset (Torus3D H.L)} {y : Torus3D H.L}
    {R : ℝ} (h : ∀ u ∈ S, (ResetGeom.torusL1Dist H.L y u : ℝ) ≤ R) :
    fullSpatialSupport (m := H.m) pSite S ⊆ suppBall pSite y R :=
  fullSpatialSupport_sub pSite fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, h u hu⟩

end Ball

/-! ## 2. One sweep -/

section Sweep

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} {s : ℕ}
  {sch : SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s}

/-- **Geometry of the boxes of a stored sweep**: diameter at most `ρ`, disjoint from the tested regions
of the other tiles of the colour, seeds attached to the box, colours in increasing order. -/
structure SwGeom (pSite : PrivCoord → Torus3D H.L) (D : SweepLoc sch) (ρ : ℝ) : Prop where
  anc : ∀ k, D.anc k ∈ (sch.cfg k).Q_test
  diam : ∀ k, ∀ x ∈ D.B k, ∀ y ∈ D.B k, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ ρ
  sep : ∀ k k', k ≠ k' → sch.color k = sch.color k' → Disjoint (D.B k) (sch.cfg k').Q_test
  seed : ∀ k ω ω', (∀ c ∈ fullSpatialSupport (m := H.m) pSite (D.B k), ω c = ω' c) →
    sch.seed k ω = sch.seed k ω'
  order : sch.order.Pairwise fun k k' => sch.color k ≤ sch.color k'

/-- Number of colours after which the node of `x` was last changed before position `j`. -/
def lev (sch : SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s) (j : ℕ) (x : Torus3D H.L) : ℕ :=
  (Finset.univ.filter fun k => k ∈ sch.order.take j ∧ x ∈ (sch.cfg k).Q_test).sup fun k =>
    (sch.color k).val + 1

variable {pSite : PrivCoord → Torus3D H.L} {D : SweepLoc sch} {ρ : ℝ}

/-- A site of the box of the tile at position `j` was last changed by an earlier colour. -/
lemma lev_le (hG : SwGeom pSite D ρ) (hnd : sch.order.Nodup) {j : ℕ} (hj : j < sch.order.length)
    {y : Torus3D H.L} (hy : y ∈ D.B sch.order[j]) : lev sch j y ≤ (sch.color sch.order[j]).val := by
  refine Finset.sup_le fun k hk => ?_
  obtain ⟨hk, hyk⟩ := (Finset.mem_filter.1 hk).2
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hk
  rw [List.length_take] at hi
  have hij : i < j := lt_of_lt_of_le hi (min_le_left _ _)
  rw [List.getElem_take] at hyk ⊢
  have hne : sch.order[j] ≠ sch.order[i] := fun h =>
    absurd ((List.Nodup.getElem_inj_iff hnd).1 h) (by omega)
  have hle : sch.color sch.order[i] ≤ sch.color sch.order[j] :=
    List.pairwise_iff_getElem.1 hG.order i j (by omega) hj hij
  refine Nat.succ_le_of_lt (lt_of_le_of_ne hle fun h => ?_)
  exact Finset.disjoint_left.1 (hG.sep _ _ hne (Fin.ext h).symm) hy hyk

omit [Fintype PrivCoord] [DecidableEq PrivCoord] in
lemma lev_mono {j : ℕ} (x : Torus3D H.L) : lev sch j x ≤ lev sch (j + 1) x :=
  Finset.sup_mono fun _ hk => Finset.mem_filter.2 ⟨Finset.mem_univ _,
    List.take_subset_take_left _ (Nat.le_succ j) (Finset.mem_filter.1 hk).2.1,
    (Finset.mem_filter.1 hk).2.2⟩

omit [Fintype PrivCoord] [DecidableEq PrivCoord] in
lemma le_lev {j : ℕ} (hj : j < sch.order.length) {x : Torus3D H.L}
    (hx : x ∈ (sch.cfg sch.order[j]).Q_test) : (sch.color sch.order[j]).val + 1 ≤ lev sch (j + 1) x := by
  refine Finset.le_sup (f := fun k => (sch.color k).val + 1) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hx⟩)
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  exact List.mem_append_right _ (List.mem_singleton_self _)

omit [Fintype PrivCoord] [DecidableEq PrivCoord] in
lemma lev_le_of {M : ℕ} (hM : ∀ k, (sch.color k).val + 1 ≤ M) (j : ℕ) (x : Torus3D H.L) :
    lev sch j x ≤ M := Finset.sup_le fun k _ => hM k

/-- The tile step reads the seed of the tile only. -/
theorem tileLayer_sample (hG : SwGeom pSite D ρ) (k : Fin sch.nT) :
    StepSample (tileLayer D k)
      (fun c => if c = D.anc k then fullSpatialSupport (m := H.m) pSite (D.B k) else ∅) fun _ => ∅ where
  sub _ _ _ _ _ := rfl
  dec c ω ω' r h := by
    funext K e
    change (if c = D.anc k then tileRes D k ω r e else (⟨false, none⟩, fun _ => voidRec)) =
      if c = D.anc k then tileRes D k ω' r e else (⟨false, none⟩, fun _ => voidRec)
    by_cases hc : c = D.anc k
    · rw [ite_eq_left hc] at h
      rw [ite_eq_left hc, ite_eq_left hc]
      unfold tileRes tileDec tileOut
      rw [hG.seed k ω ω' h]
    · rw [ite_eq_right hc, ite_eq_right hc]
  out _ _ _ _ _ := rfl

/-- **Locality inside a sweep.** -/
theorem sweepPre_loc (hG : SwGeom pSite D ρ) (hD : SweepLocOK D) (hnd : sch.order.Nodup) (hρ : 0 ≤ ρ)
    (u v : ℝ) {R : ℝ} (hR : 0 ≤ R)
    {p : FullOmega H.L H.m PrivCoord PrivVal → (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)}
    (h0 : NodeLoc (fun x => suppBall pSite x R) (fun ω => (p ω).1) fun ω => (p ω).2)
    (j : ℕ) (hj : j ≤ sch.order.length) :
    NodeLoc (fun x => suppBall pSite x (R + ρ * lev sch j x)) (fun ω => (sweepPre D u v ω (p ω) j).1)
      fun ω => (sweepPre D u v ω (p ω) j).2 := by
  induction j with
  | zero =>
    intro x ω ω' h
    exact h0 x ω ω' fun c hc => h c (suppBall_sub pSite (d := 0)
      (by rw [ResetGeom.torusL1Dist_self, Nat.cast_zero])
      (by rw [zero_add]; exact le_add_of_nonneg_right (mul_nonneg hρ (Nat.cast_nonneg _))) hc)
  | succ j ih =>
    have hj' : j < sch.order.length := hj
    have ih := ih hj'.le
    simp only [sweepPre_succ D u v _ _ j hj']
    -- a changed site
    have hin : ∀ x ∈ (sch.cfg sch.order[j]).Q_test,
        ρ * ((sch.color sch.order[j]).val + 1) ≤ ρ * lev sch (j + 1) x :=
      fun x hx => mul_le_mul_of_nonneg_left (by exact_mod_cast le_lev hj' hx) hρ
    have hlow : ∀ y ∈ D.B sch.order[j], ρ * lev sch j y ≤ ρ * (sch.color sch.order[j]).val :=
      fun y hy => mul_le_mul_of_nonneg_left (by exact_mod_cast lev_le hG hnd hj' hy) hρ
    generalize sch.order[j] = k at *
    have hnb' : ∀ x c, c ∈ (tileLayer D k).nb' x →
        (x ∈ (sch.cfg k).Q_test ∧ c = D.anc k) ∨ (c = x ∧ c ≠ D.anc k) := by
      intro x c hc
      change c ∈ if x ∈ (sch.cfg k).Q_test then ({D.anc k} : Finset (Torus3D H.L)) else {x} at hc
      by_cases hx : x ∈ (sch.cfg k).Q_test
      · rw [ite_eq_left hx] at hc
        exact Or.inl ⟨hx, Finset.mem_singleton.1 hc⟩
      · rw [ite_eq_right hx] at hc
        have hcx := Finset.mem_singleton.1 hc
        exact Or.inr ⟨hcx, fun h => hx (hcx ▸ h ▸ hG.anc k)⟩
    refine nodeLoc_step (tileLayer_reads hD k) (tileLayer_sample hG k) ih (fun x c hc y hy => ?_)
      (fun x c hc => ?_) fun _ => Finset.empty_subset _
    · rcases hnb' x c hc with ⟨hx, rfl⟩ | ⟨rfl, hne⟩
      · rw [nb_anc] at hy
        have h2 := hlow y hy
        have h3 := hin x hx
        exact suppBall_sub pSite (hG.diam k x ((hD.box k).test hx) y hy) (by linarith)
      · have hy' : y ∈ if c = D.anc k then D.B k else ({c} : Finset (Torus3D H.L)) := hy
        rw [ite_eq_right hne] at hy'
        rw [Finset.mem_singleton.1 hy']
        have h1 : (lev sch j c : ℝ) ≤ lev sch (j + 1) c := by exact_mod_cast lev_mono c
        have h2 := mul_le_mul_of_nonneg_left h1 hρ
        exact suppBall_sub pSite (d := 0) (by rw [ResetGeom.torusL1Dist_self, Nat.cast_zero])
          (by linarith)
    · rcases hnb' x c hc with ⟨hx, rfl⟩ | ⟨_, hne⟩
      · rw [ite_eq_left rfl]
        refine supp_sub_ball pSite fun u hu => (hG.diam k x ((hD.box k).test hx) u hu).trans ?_
        have h3 := hin x hx
        have h4 := mul_nonneg hρ (Nat.cast_nonneg (α := ℝ) (sch.color k).val)
        linarith
      · rw [ite_eq_right hne]; exact Finset.empty_subset _

end Sweep

/-! ## 3. The run -/

section Run

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type}
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}

/-- Radii of the layers of one stage: box diameter of the sweep, first reset, clearing, second reset. -/
structure LayerRad where
  sw : ℝ
  r1 : ℝ
  cl : ℝ
  r2 : ℝ

/-- **Geometry of the stored run**: at most `M` colours, and the ranges of the layers of stage `s + 1` are
bounded by `ρ s`. -/
structure RunGeom (pSite : PrivCoord → Torus3D H.L) (D : RunLoc sch) (M : ℕ) (ρ : Fin H.m → LayerRad) :
    Prop where
  sw : ∀ s, SwGeom pSite (D.sweep s) (ρ s).sw
  colours : ∀ s k, ((sch s).color k).val + 1 ≤ M
  sw_nn : ∀ s, 0 ≤ (ρ s).sw
  r1_nn : ∀ s, 0 ≤ (ρ s).r1
  cl_nn : ∀ s, 0 ≤ (ρ s).cl
  r2_nn : ∀ s, 0 ≤ (ρ s).r2
  r1 : ∀ s x, ∀ y ∈ (D.reset1 s).Nb x, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (ρ s).r1
  r2 : ∀ s x, ∀ y ∈ (D.reset2 s).Nb x, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (ρ s).r2
  clN : ∀ s x, ∀ y ∈ (D.clear s).Nb x, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (ρ s).cl
  clN' : ∀ s x, ∀ y ∈ (D.clear s).nb' x, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (ρ s).cl
  clS : ∀ s, StepSample (clearLayer (D.clear s)) (fun y => suppBall pSite y (ρ s).cl)
    fun y => suppBall pSite y (ρ s).cl

/-- Radius after sweep and first reset, from the radius at the start of the stage. -/
def midRad (M : ℕ) (r : LayerRad) (R : ℝ) : ℝ := R + r.sw * M + r.r1

/-- Radius after `n` stages. -/
def runRad (M : ℕ) (ρ : Fin H.m → LayerRad) : ℕ → ℝ
  | 0 => 0
  | n + 1 => if h : n < H.m then midRad M (ρ ⟨n, h⟩) (runRad M ρ n) + 2 * (ρ ⟨n, h⟩).cl + (ρ ⟨n, h⟩).r2
      else runRad M ρ n

variable {pSite : PrivCoord → Torus3D H.L} {D : RunLoc sch} {M : ℕ} {ρ : Fin H.m → LayerRad} {u v : ℝ}

lemma runRad_nn (hG : RunGeom pSite D M ρ) (n : ℕ) : 0 ≤ runRad M ρ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    unfold runRad midRad
    split_ifs with h
    · have h1 := mul_nonneg (hG.sw_nn ⟨n, h⟩) (Nat.cast_nonneg (α := ℝ) M)
      have h2 := hG.r1_nn ⟨n, h⟩
      have h3 := hG.cl_nn ⟨n, h⟩
      have h4 := hG.r2_nn ⟨n, h⟩
      linarith
    · exact ih

/-- A larger radius is allowed. -/
lemma nodeLoc_mono {C : FullOmega H.L H.m PrivCoord PrivVal → Torus3D H.L → Finset ℝ}
    {r : FullOmega H.L H.m PrivCoord PrivVal → ℝ → Torus3D H.L → SRec} {R R' : Torus3D H.L → ℝ}
    (h : ∀ x, R x ≤ R' x) (hl : NodeLoc (fun x => suppBall pSite x (R x)) C r) :
    NodeLoc (fun x => suppBall pSite x (R' x)) C r := fun x ω ω' hag =>
  hl x ω ω' fun c hc => hag c (suppBall_sub pSite (d := 0)
    (by rw [ResetGeom.torusL1Dist_self, Nat.cast_zero]) (by rw [zero_add]; exact h x) hc)

/-- Locality of a stored reset. -/
lemma reset_loc {R0 : ResetLoc (Torus3D H.L)} (hR0 : ResetLocOK R0) (f : SRec → SRec) {d R : ℝ}
    (hN : ∀ x, ∀ y ∈ R0.Nb x, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ d)
    {q : FullOmega H.L H.m PrivCoord PrivVal → Pr H}
    (h : NodeLoc (fun x => suppBall pSite x R) (fun ω => (q ω).1) fun ω => (q ω).2) :
    NodeLoc (fun x => suppBall pSite x (R + d))
      (fun ω => (stepPair (R0.layer (FullOmega H.L H.m PrivCoord PrivVal) f) u v ω (q ω)).1)
      fun ω => (stepPair (R0.layer (FullOmega H.L H.m PrivCoord PrivVal) f) u v ω (q ω)).2 := by
  refine nodeLoc_step (hR0.reads _ f) (Q := fun _ => ∅) (Q' := fun _ => ∅)
    ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ h (fun x c hc y hy => ?_)
    (fun _ _ _ => Finset.empty_subset _) fun _ => Finset.empty_subset _
  obtain rfl := Finset.mem_singleton.1 (show c ∈ ({x} : Finset (Torus3D H.L)) from hc)
  exact suppBall_sub pSite (hN c y hy) (by linarith)

/-- After sweep and first reset. -/
theorem midPair_loc_step (hG : RunGeom pSite D M ρ) (hD : RunLocOK D u v) (s : Fin H.m) {R : ℝ}
    (hR : 0 ≤ R) {p : FullOmega H.L H.m PrivCoord PrivVal → Pr H}
    (h : NodeLoc (fun x => suppBall pSite x R) (fun ω => (p ω).1) fun ω => (p ω).2) :
    NodeLoc (fun x => suppBall pSite x (midRad M (ρ s) R)) (fun ω => (midPair D u v ω s (p ω)).1)
      fun ω => (midPair D u v ω s (p ω)).2 := by
  have h1 := sweepPre_loc (hG.sw s) (hD.sweep s) (hD.valid s).order_nodup (hG.sw_nn s) u v hR h _ le_rfl
  have h2 := nodeLoc_mono (R' := fun _ => R + (ρ s).sw * M) (fun x => by
    have h3 : (lev (sch s) (sch s).order.length x : ℝ) ≤ M := by
      exact_mod_cast lev_le_of (hG.colours s) _ x
    have := mul_le_mul_of_nonneg_left h3 (hG.sw_nn s)
    linarith) h1
  exact reset_loc (hD.reset1 s) promote (hG.r1 s) h2

/-- **Locality of cuts and records at every stage boundary.** -/
theorem runPair_loc (hG : RunGeom pSite D M ρ) (hD : RunLocOK D u v) (n : ℕ) :
    NodeLoc (fun x => suppBall pSite x (runRad M ρ n)) (fun ω => (runPair D u v ω n).1)
      fun ω => (runPair D u v ω n).2 := by
  induction n with
  | zero => exact fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  | succ n ih =>
    by_cases hn : n < H.m
    swap
    · have e1 : runRad M ρ (n + 1) = runRad M ρ n := dite_eq_right hn
      have e2 : ∀ ω, runPair D u v ω (n + 1) = runPair D u v ω n := fun ω => dite_eq_right hn
      simp only [e1, e2]
      exact ih
    set s : Fin H.m := ⟨n, hn⟩
    have e1 : runRad M ρ (n + 1) = midRad M (ρ s) (runRad M ρ n) + 2 * (ρ s).cl + (ρ s).r2 :=
      dite_eq_left hn
    have e2 : ∀ ω, runPair D u v ω (n + 1) = stagePair D u v ω s (runPair D u v ω n) :=
      fun ω => dite_eq_left hn
    simp only [e1, e2]
    have h1 := midPair_loc_step hG hD s (runRad_nn hG n) ih
    by_cases hc : s.val + 1 ≤ H.J_clear
    swap
    · simp only [stagePair_noclear _ s hc]
      exact nodeLoc_mono (fun _ => by linarith [hG.cl_nn s, hG.r2_nn s]) h1
    have e3 : ∀ ω, stagePair D u v ω s (runPair D u v ω n) =
        stepPair ((D.reset2 s).layer _ id) u v ω (clearPair D u v ω s (runPair D u v ω n)) :=
      fun ω => ite_eq_left hc
    simp only [e3]
    refine reset_loc (hD.reset2 s) id (hG.r2 s) ?_
    have hR := runRad_nn hG n
    have h2 := mul_nonneg (hG.sw_nn s) (Nat.cast_nonneg (α := ℝ) M)
    have h3 := hG.r1_nn s
    have h4 := hG.cl_nn s
    have h5 : 0 ≤ midRad M (ρ s) (runRad M ρ n) := by unfold midRad; linarith
    refine nodeLoc_step (clearLayer_reads (hD.clear s)) (hG.clS s) h1 (fun x c hc y hy => ?_)
      (fun x c hc => ?_) fun x => ?_
    · exact (suppBall_sub pSite (hG.clN s c y hy) le_rfl).trans
        (suppBall_sub pSite (hG.clN' s x c hc) (by linarith))
    · exact suppBall_sub pSite (hG.clN' s x c hc) (by linarith)
    · exact suppBall_sub pSite (d := 0) (by rw [ResetGeom.torusL1Dist_self, Nat.cast_zero])
        (by linarith)

/-- **Locality after the first reset** (the input `hloc` of `GapLoc.postSweepReplay_of_run`). -/
theorem midPair_loc (hG : RunGeom pSite D M ρ) (hD : RunLocOK D u v) (s : Fin H.m) :
    NodeLoc (fun x => suppBall pSite x (midRad M (ρ s) (runRad M ρ s.val)))
      (fun ω => (midPair D u v ω s (runPair D u v ω s.val)).1)
      fun ω => (midPair D u v ω s (runPair D u v ω s.val)).2 :=
  midPair_loc_step hG hD s (runRad_nn hG _) (runPair_loc hG hD _)

end Run

/-! ## 4. The support of the failure event -/

section Ord

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  {F : SeedFam P_priv I pSite} {A_pass : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool}

/-- The seed of a tile reads coordinates attached to its box. -/
theorem sched_seed_box {s : Fin H.m} {D : SweepLoc (sched F A_pass signOf s)} (hD : SweepLocOK D)
    (k : Fin (sched F A_pass signOf s).nT) (ω ω' : FullOmega H.L H.m PrivCoord PrivVal)
    (h : ∀ c ∈ fullSpatialSupport (m := H.m) pSite (D.B k), ω c = ω' c) :
    (sched F A_pass signOf s).seed k ω = (sched F A_pass signOf s).seed k ω' := by
  funext c
  refine seed_agree F A_pass signOf s k c (h _ ?_).symm
  refine fullSpatialSupport_sub pSite ((I.K0_sub_test s k false).trans (hD.box k).test)
    (readCoords_sub F s k ?_)
  exact Finset.mem_image_of_mem _ (Finset.mem_univ c)

/-- **`SwGeom` for the concrete schedule**: only the geometry of the boxes is left. -/
theorem swGeom_sched {s : Fin H.m} {D : SweepLoc (sched F A_pass signOf s)} (hD : SweepLocOK D) {ρ : ℝ}
    (hanc : ∀ k, D.anc k ∈ (I.cfg s k false).Q_test)
    (hdiam : ∀ k, ∀ x ∈ D.B k, ∀ y ∈ D.B k, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ ρ)
    (hsep : ∀ k k', k ≠ k' → I.color s k = I.color s k' → Disjoint (D.B k) (I.cfg s k' false).Q_test) :
    SwGeom pSite D ρ where
  anc := hanc
  diam := hdiam
  sep := hsep
  seed := sched_seed_box hD
  order := sched_order_colour F A_pass signOf s

variable {D : RunLoc fun s : Fin H.m => sched F A_pass signOf s} {M : ℕ} {ρ : Fin H.m → LayerRad}

/-- **Support of `ordFail`**, in a ball of any radius `R` which contains the domain of the tile. -/
theorem ordFail_supp (hG : RunGeom pSite D M ρ) (hD : RunLocOK D P.u P.v) (s : Fin H.m)
    (y : Torus3D H.L) {R : ℝ} (hR : runRad M ρ s.val + (ρ s).sw * M ≤ R) :
    ResetGeom.dependsOnlyOn (suppBall pSite y R) (ordFail D s y) := by
  -- one direction suffices
  suffices key : ∀ ω ω' : FullOmega H.L H.m PrivCoord PrivVal, (∀ i ∈ suppBall pSite y R, ω i = ω' i) →
      ω ∈ ordFail D s y → ω' ∈ ordFail D s y from
    fun ω ω' h => ⟨key ω ω' h, key ω' ω fun i hi => (h i hi).symm⟩
  classical
  intro ω ω' hag hω
  obtain ⟨hy, E, hE, hES, hr⟩ := (Finset.mem_filter.1 hω).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hy, E, hE, ?_⟩
  set k := (I.grid s).tileOf y with hk
  have hS := hD.sweep s
  have hV := hD.valid s
  have hj := idx_lt (F := F) (A_pass := A_pass) (signOf := signOf) s k
  have hjk : (sched F A_pass signOf s).order[(sched F A_pass signOf s).order.idxOf k] = k :=
    List.getElem_idxOf hj
  have hyB : y ∈ (D.sweep s).B k := (hS.box k).test (by rw [hy]; exact chargeSite_mem_Qtest I s k false)
  have hR0 := runRad_nn hG s.val
  have hcol : (((I.color s k).val : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast hG.colours s k
  have hcol' := mul_le_mul_of_nonneg_left hcol (hG.sw_nn s)
  have hcol'' := mul_nonneg (hG.sw_nn s) (Nat.cast_nonneg (α := ℝ) (I.color s k).val)
  -- the records and cuts in the box
  have hloc := sweepPre_loc (hG.sw s) hS hV.order_nodup (hG.sw_nn s) P.u P.v hR0
    (runPair_loc hG hD s.val) _ hj.le
  have hbox : ∀ x ∈ (D.sweep s).B k,
      (tilePre (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) k).1 x =
        (tilePre (D.sweep s) P.u P.v ω' (runPair D P.u P.v ω' s.val) k).1 x ∧
      ∀ e, (tilePre (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) k).2 e x =
        (tilePre (D.sweep s) P.u P.v ω' (runPair D P.u P.v ω' s.val) k).2 e x := by
    intro x hx
    refine hloc x ω ω' fun c hc => hag c (suppBall_sub pSite ((hG.sw s).diam k y hyB x hx) ?_ hc)
    have h1 := lev_le (hG.sw s) hV.order_nodup hj (y := x) (by rw [hjk]; exact hx)
    rw [hjk] at h1
    have h2 : (lev (sched F A_pass signOf s) ((sched F A_pass signOf s).order.idxOf k) x : ℝ) ≤
        (I.color s k).val := by exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_left h2 (hG.sw_nn s)
    linarith
  have hseed : (sched F A_pass signOf s).seed k ω = (sched F A_pass signOf s).seed k ω' :=
    (hG.sw s).seed k ω ω' fun c hc => hag c
      (supp_sub_ball pSite (fun u hu => ((hG.sw s).diam k y hyB u hu).trans (by linarith)) hc)
  -- the cuts of the anchor
  have hcuts : runTileCuts D ω s k = runTileCuts D ω' s k := by
    have hL := tileLayer_reads hS k
    have hnb : ∀ x ∈ (tileLayer (D.sweep s) k).nb ((D.sweep s).anc k), x ∈ (D.sweep s).B k :=
      fun x hx => (nb_anc (D := D.sweep s) k) ▸ hx
    have hI := Finset.biUnion_congr (rfl : (tileLayer (D.sweep s) k).nb ((D.sweep s).anc k) = _)
      fun x hx => (hbox x (hnb x hx)).1
    have hsub : ∀ e, (tileLayer (D.sweep s) k).sub ((D.sweep s).anc k) ω
        ((tilePre (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) k).2 e) =
        (tileLayer (D.sweep s) k).sub ((D.sweep s).anc k) ω'
        ((tilePre (D.sweep s) P.u P.v ω' (runPair D P.u P.v ω' s.val) k).2 e) := fun e =>
      hL.sub _ ω _ _ fun x hx => (hbox x (hnb x hx)).2 e
    unfold runTileCuts tileCuts ancCuts
    rw [hI]
    simp only [hsub]
  refine ⟨hcuts ▸ hES, (rejected_congr hseed ?_ fun x hx => (hbox x hx).2 E).1 hr⟩
  exact congrArg (fun S => repOf P.u P.v (cellOf S E)) hcuts

end Ord

end

end Anderson3D.GapCGlue
