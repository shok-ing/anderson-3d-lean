import Anderson3D.GapAProb

/-!
# Part A, probability transfer with pre-read tile coordinates

`GapAProb` transfers `tileP T` to the full product space when the history cylinder reads none of
the tile's coordinates. Across colours this fails: a later tile's late cascade can query a site
already processed by an earlier-colour tile, whose `r = 0` flip the earlier tile has read.

Here some tile coordinates `R0` (e.g. the `r = 0` flips of previously processed sites) are not
read from fresh full coordinates but **fed constants** `v` (fixed by the history cylinder), while
the remaining tile coordinates are pulled from fresh full coordinates as before. Then, exactly,

  `P_full(C ∩ {pull' ∈ F}) · tileP(cyl(R0, v)) = tileP(F ∩ cyl(R0, v)) · P_full(C)`

(`pull_fixed_cyl_law`), i.e. the conditional law of the fed tile sample given `C` is `tileP`
conditioned on the cylinder `{ω|_{R0} = v}`. So the hypothesis replacing `hpast` is:

* `C` reads none of the *fresh* tile coordinates (`R0`'s images may be read by the history), and
* the tile-side **conditional** bound `tileP(F ∩ cyl(R0,v)) ≤ b · tileP(cyl(R0,v))`.

If the history cylinder fixes the `R0` images to `v` (`hfix`), the unmodified sample `E.pull`
equals the fed one on `C` (`filter_pull_eq_pullFixed`), so no change to the execution's seeds is
needed (`cyl_fail_le_of_fixed`, `tileFailPiece_prob_le_of_fixed`). When `F` does not read `R0`,
the conditional bound follows from the unconditional one (`inter_cylinder_le_of_not_read`).
-/

namespace Anderson3D.GapAProb

open scoped BigOperators
open Anderson3D
open Anderson3D.StageState
open Anderson3D.OrdinaryTile
open Anderson3D.Multiscale
open AndersonTools

noncomputable section

set_option linter.unusedSectionVars false

section GenericFixed

variable {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {VA : ιA → Type*}
  [∀ i, Fintype (VA i)] [∀ i, DecidableEq (VA i)]
  {ιB : Type*} [Fintype ιB] [DecidableEq ιB] {VB : ιB → Type*}
  [∀ j, Fintype (VB j)] [∀ j, DecidableEq (VB j)]

/-- Restriction of a product space to the coordinates outside `R0`. -/
def restrictSpace (PB : Replay.FiniteProductSpace ιB VB) (R0 : Finset ιB) :
    Replay.FiniteProductSpace {j // j ∉ R0} (fun j => VB j.1) where
  margin j x := PB.margin j.1 x
  margin_nonneg j x := PB.margin_nonneg j.1 x
  margin_sum_one j := PB.margin_sum_one j.1

/-- Glue the fixed values `v` on `R0` with free values `b'` off `R0`. -/
def glueOmega (R0 : Finset ιB) (v : (j : ιB) → VB j) (b' : (j : {j // j ∉ R0}) → VB j.1) :
    (j : ιB) → VB j :=
  fun j => if h : j ∈ R0 then v j else b' ⟨j, h⟩

lemma prob_glueOmega (PB : Replay.FiniteProductSpace ιB VB) (R0 : Finset ιB)
    (v : (j : ιB) → VB j) (b' : (j : {j // j ∉ R0}) → VB j.1) :
    PB.prob (glueOmega R0 v b') =
      (∏ j ∈ R0, PB.margin j (v j)) * (restrictSpace PB R0).prob b' := by
  unfold Replay.FiniteProductSpace.prob
  rw [← Finset.prod_mul_prod_compl R0]
  congr 1
  · exact Finset.prod_congr rfl fun j hj => by simp [glueOmega, hj]
  · rw [Finset.prod_subtype R0ᶜ (p := fun j => j ∉ R0) (fun x => Finset.mem_compl)
      (fun j => PB.margin j (glueOmega R0 v b' j))]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [glueOmega, j.2, restrictSpace]

/-- **Splitting identity**: `PB(F ∩ cyl(R0, v)) = PB(cyl(R0, v)) · PB|_{R0ᶜ}({b' | glue v b' ∈ F})`. -/
theorem eventProb_inter_cylinder_split (PB : Replay.FiniteProductSpace ιB VB) (R0 : Finset ιB)
    (v : (j : ιB) → VB j) (F : Finset ((j : ιB) → VB j)) :
    PB.eventProb (F ∩ Replay.FiniteProductSpace.cylinder R0 v) =
      PB.eventProb (Replay.FiniteProductSpace.cylinder R0 v) *
        (restrictSpace PB R0).eventProb (Finset.univ.filter fun b' => glueOmega R0 v b' ∈ F) := by
  rw [Replay.FiniteProductSpace.eventProb_cylinder]
  unfold Replay.FiniteProductSpace.eventProb
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij' (fun b' _ => glueOmega R0 v b') (fun b _ j => b j.1) ?_ ?_ ?_ ?_ ?_
  · intro b' hb'
    have hb'' : glueOmega R0 v b' ∈ F := (Finset.mem_filter.mp hb').2
    refine Finset.mem_inter.mpr ⟨hb'', ?_⟩
    simp only [Replay.FiniteProductSpace.cylinder, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj; simp [glueOmega, hj]
  · intro b hb
    have hb1 := (Finset.mem_inter.mp hb).1
    have hb2 := (Finset.mem_inter.mp hb).2
    simp only [Replay.FiniteProductSpace.cylinder, Finset.mem_filter, Finset.mem_univ,
      true_and] at hb2
    have hglue : glueOmega R0 v (fun j : {j // j ∉ R0} => b j.1) = b := by
      funext j
      by_cases hj : j ∈ R0
      · simp [glueOmega, hj, hb2 j hj]
      · simp [glueOmega, hj]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hglue, hb1]
  · intro b' _
    funext j; simp [glueOmega, j.2]
  · intro b hb
    have hb2 := (Finset.mem_inter.mp hb).2
    simp only [Replay.FiniteProductSpace.cylinder, Finset.mem_filter, Finset.mem_univ,
      true_and] at hb2
    funext j
    by_cases hj : j ∈ R0
    · simp [glueOmega, hj, hb2 j hj]
    · simp [glueOmega, hj]
  · intro b' _
    rw [prob_glueOmega]

/-- **Conditional pullback law with fed coordinates.** The tile-side sample is `v` on `R0` and is
pulled back from `PA` along an injective margin-preserving `e` off `R0`. For any `C` not reading
the image of `e`:
`PA(C ∩ {glue v (pull ω) ∈ F}) · PB(cyl(R0,v)) = PB(F ∩ cyl(R0,v)) · PA(C)`. -/
theorem pull_fixed_cyl_law (PA : Replay.FiniteProductSpace ιA VA)
    (PB : Replay.FiniteProductSpace ιB VB) (R0 : Finset ιB) (v : (j : ιB) → VB j)
    (e : {j // j ∉ R0} → ιA) (he : Function.Injective e) (dec : ∀ j, VA (e j) ≃ VB j.1)
    (hmarg : ∀ j x, PA.margin (e j) x = PB.margin j.1 (dec j x))
    (C : Finset ((i : ιA) → VA i))
    (hC : ResetGeom.dependsOnlyOn (Finset.univ \ Finset.univ.image e) C)
    (F : Finset ((j : ιB) → VB j)) :
    PA.eventProb (C.filter fun ω => glueOmega R0 v (pullOmega e dec ω) ∈ F) *
        PB.eventProb (Replay.FiniteProductSpace.cylinder R0 v) =
      PB.eventProb (F ∩ Replay.FiniteProductSpace.cylinder R0 v) * PA.eventProb C := by
  have h := pull_cyl_law PA (restrictSpace PB R0) e he dec hmarg C hC
    (Finset.univ.filter fun b' => glueOmega R0 v b' ∈ F)
  have hset : (C.filter fun ω => glueOmega R0 v (pullOmega e dec ω) ∈ F) =
      C.filter fun ω => pullOmega e dec ω ∈
        (Finset.univ.filter fun b' => glueOmega R0 v b' ∈ F) := by
    ext ω; simp
  rw [hset, h, eventProb_inter_cylinder_split PB R0 v F]
  ring

/-- Bound form: given the conditional bound `PB(F ∩ cyl) ≤ b · PB(cyl)` with `PB(cyl) > 0`. -/
theorem pull_fixed_cyl_le (PA : Replay.FiniteProductSpace ιA VA)
    (PB : Replay.FiniteProductSpace ιB VB) (R0 : Finset ιB) (v : (j : ιB) → VB j)
    (e : {j // j ∉ R0} → ιA) (he : Function.Injective e) (dec : ∀ j, VA (e j) ≃ VB j.1)
    (hmarg : ∀ j x, PA.margin (e j) x = PB.margin j.1 (dec j x))
    (C : Finset ((i : ιA) → VA i))
    (hC : ResetGeom.dependsOnlyOn (Finset.univ \ Finset.univ.image e) C)
    (F : Finset ((j : ιB) → VB j)) {b : ℝ}
    (hpos : 0 < PB.eventProb (Replay.FiniteProductSpace.cylinder R0 v))
    (hF : PB.eventProb (F ∩ Replay.FiniteProductSpace.cylinder R0 v) ≤
      b * PB.eventProb (Replay.FiniteProductSpace.cylinder R0 v)) :
    PA.eventProb (C.filter fun ω => glueOmega R0 v (pullOmega e dec ω) ∈ F) ≤
      b * PA.eventProb C := by
  have hlaw := pull_fixed_cyl_law PA PB R0 v e he dec hmarg C hC F
  have hC0 := Replay.FiniteProductSpace.eventProb_nonneg PA C
  have key : PA.eventProb (C.filter fun ω => glueOmega R0 v (pullOmega e dec ω) ∈ F) *
      PB.eventProb (Replay.FiniteProductSpace.cylinder R0 v) ≤
      (b * PA.eventProb C) * PB.eventProb (Replay.FiniteProductSpace.cylinder R0 v) := by
    rw [hlaw]
    calc PB.eventProb (F ∩ Replay.FiniteProductSpace.cylinder R0 v) * PA.eventProb C
        ≤ (b * PB.eventProb (Replay.FiniteProductSpace.cylinder R0 v)) * PA.eventProb C :=
          mul_le_mul_of_nonneg_right hF hC0
      _ = (b * PA.eventProb C) * PB.eventProb (Replay.FiniteProductSpace.cylinder R0 v) := by ring
  exact le_of_mul_le_mul_right key hpos

/-- Positivity of a cylinder whose fixed values have positive margins. -/
lemma eventProb_cylinder_pos (PB : Replay.FiniteProductSpace ιB VB) (R0 : Finset ιB)
    (v : (j : ιB) → VB j) (hv : ∀ j ∈ R0, 0 < PB.margin j (v j)) :
    0 < PB.eventProb (Replay.FiniteProductSpace.cylinder R0 v) := by
  rw [Replay.FiniteProductSpace.eventProb_cylinder]
  exact Finset.prod_pos hv

/-- `glueOmega R0 v (pullOmega e dec ·)` reads only the image of `e`. -/
lemma glue_pull_dependsOnlyOn (R0 : Finset ιB) (v : (j : ιB) → VB j)
    (e : {j // j ∉ R0} → ιA) (dec : ∀ j, VA (e j) ≃ VB j.1)
    {S : Finset ιA} (hS : Finset.univ.image e ⊆ S) {C : Finset ((i : ιA) → VA i)}
    (hC : ResetGeom.dependsOnlyOn S C) (F : Finset ((j : ιB) → VB j)) :
    ResetGeom.dependsOnlyOn S (C.filter fun ω => glueOmega R0 v (pullOmega e dec ω) ∈ F) := by
  have hset : (C.filter fun ω => glueOmega R0 v (pullOmega e dec ω) ∈ F) =
      C.filter fun ω => pullOmega e dec ω ∈
        (Finset.univ.filter fun b' => glueOmega R0 v b' ∈ F) := by
    ext ω; simp
  rw [hset]
  exact dependsOnlyOn_filter_pull e dec hS hC _

/-- If `F` does not read `R0`, the conditional bound on `cyl(R0, v)` follows from the
unconditional one (exact independence). This covers tiles whose failure event never reads the
fed coordinates (e.g. no late cascade reaching a processed site). -/
theorem inter_cylinder_le_of_not_read (PB : Replay.FiniteProductSpace ιB VB) (R0 : Finset ιB)
    (v : (j : ιB) → VB j) (F : Finset ((j : ιB) → VB j))
    (hF : ResetGeom.dependsOnlyOn (Finset.univ \ R0) F) {b : ℝ} (hb : PB.eventProb F ≤ b) :
    PB.eventProb (F ∩ Replay.FiniteProductSpace.cylinder R0 v) ≤
      b * PB.eventProb (Replay.FiniteProductSpace.cylinder R0 v) := by
  have hcyl : ResetGeom.dependsOnlyOn R0 (Replay.FiniteProductSpace.cylinder R0 v) := by
    intro ω₁ ω₂ h
    simp only [Replay.FiniteProductSpace.cylinder, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h1 i hi => (h i hi).symm.trans (h1 i hi), fun h2 i hi => (h i hi).trans (h2 i hi)⟩
  rw [ResetGeom.eventProb_inter_disjoint_supp PB disjoint_sdiff_self_left F _ hF hcyl]
  exact mul_le_mul_of_nonneg_right hb (Replay.FiniteProductSpace.eventProb_nonneg _ _)

end GenericFixed

/-! ## Tile instance: restricting a full embedding to the fresh coordinates -/

section TileFixed

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}

namespace TileFullEmbedding

variable {s l : ℕ} {T : TileConfig P H s l}

/-- Embedding restricted to the fresh coordinates (outside `R0`). -/
def freshEmb (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) :
    {c // c ∉ R0} → FullCoord H.L H.m PrivCoord :=
  fun c => E.emb c.1

lemma freshEmb_inj (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) :
    Function.Injective (E.freshEmb R0) :=
  fun _ _ h => Subtype.ext (E.emb_inj h)

/-- Fed tile sample: `v` on `R0`, pulled back from the full sample elsewhere. -/
def pullFixed (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) : TileOmega P H T :=
  glueOmega R0 v (pullOmega (E.freshEmb R0) (fun c => E.dec c.1) ω)

/-- Fresh full coordinates read by the fed tile sample. -/
def freshReadCoords (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) :
    Finset (FullCoord H.L H.m PrivCoord) :=
  Finset.univ.image (E.freshEmb R0)

lemma pullFixed_apply_mem (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (c : TileCoord H.L T.numSlots T.U_phys (H.m - s))
    (hc : c ∈ R0) : E.pullFixed R0 v ω c = v c := by
  simp [pullFixed, glueOmega, hc]

lemma pullFixed_apply_not_mem (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (c : TileCoord H.L T.numSlots T.U_phys (H.m - s))
    (hc : c ∉ R0) : E.pullFixed R0 v ω c = E.pull ω c := by
  simp only [pullFixed, glueOmega, dite_eq_right hc]; rfl

lemma freshReadCoords_sub (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) :
    E.freshReadCoords R0 ⊆ E.readCoords := by
  intro c hc
  simp only [freshReadCoords, readCoords, Finset.mem_image, Finset.mem_univ, true_and] at hc ⊢
  obtain ⟨c', rfl⟩ := hc
  exact ⟨c'.1, rfl⟩

/-- **Conditional tile law with fed coordinates** (exact). -/
theorem fixed_cyl_law (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T)
    (C : Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (hC : ResetGeom.dependsOnlyOn (Finset.univ \ E.freshReadCoords R0) C)
    (F : Finset (TileOmega P H T)) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (C.filter fun ω => E.pullFixed R0 v ω ∈ F) *
        (tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v) =
      (tileP T).eventProb (F ∩ Replay.FiniteProductSpace.cylinder R0 v) *
        (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb C :=
  pull_fixed_cyl_law _ (tileP T) R0 v (E.freshEmb R0) (E.freshEmb_inj R0) (fun c => E.dec c.1)
    (fun c x => E.margin_eq c.1 x) C hC F

/-- **Conditional cylinder failure bound with fed coordinates.** -/
theorem fixed_cyl_fail_le (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T)
    (C : Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (hC : ResetGeom.dependsOnlyOn (Finset.univ \ E.freshReadCoords R0) C)
    (F : Finset (TileOmega P H T)) {b : ℝ}
    (hpos : 0 < (tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v))
    (hF : (tileP T).eventProb (F ∩ Replay.FiniteProductSpace.cylinder R0 v) ≤
      b * (tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v)) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (C.filter fun ω => E.pullFixed R0 v ω ∈ F) ≤
      b * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb C :=
  pull_fixed_cyl_le _ (tileP T) R0 v (E.freshEmb R0) (E.freshEmb_inj R0) (fun c => E.dec c.1)
    (fun c x => E.margin_eq c.1 x) C hC F hpos hF

/-- Support of the fed failure piece. -/
lemma fixed_dependsOnlyOn_filter (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T)
    {S : Finset (FullCoord H.L H.m PrivCoord)} (hS : E.readCoords ⊆ S)
    {C : Finset (FullOmega H.L H.m PrivCoord PrivVal)} (hC : ResetGeom.dependsOnlyOn S C)
    (F : Finset (TileOmega P H T)) :
    ResetGeom.dependsOnlyOn S (C.filter fun ω => E.pullFixed R0 v ω ∈ F) :=
  glue_pull_dependsOnlyOn R0 v (E.freshEmb R0) (fun c => E.dec c.1)
    ((E.freshReadCoords_sub R0).trans hS) hC F

/-- On a cylinder `C` that fixes the tile's `R0` coordinates to `v` (because the history has
read them), the unmodified tile sample `E.pull` coincides with the fed sample. -/
lemma filter_pull_eq_pullFixed (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T)
    (C : Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (hfix : ∀ ω ∈ C, ∀ c ∈ R0, E.pull ω c = v c) (F : Finset (TileOmega P H T)) :
    (C.filter fun ω => E.pull ω ∈ F) = C.filter fun ω => E.pullFixed R0 v ω ∈ F := by
  refine Finset.filter_congr fun ω hω => ?_
  have heq : E.pull ω = E.pullFixed R0 v ω := funext fun c => by
    by_cases hc : c ∈ R0
    · rw [E.pullFixed_apply_mem R0 v ω c hc, hfix ω hω c hc]
    · rw [E.pullFixed_apply_not_mem R0 v ω c hc]
  rw [heq]

/-- **Conditional cylinder bound for the unmodified tile sample**: if the history cylinder `C`
fixes the already-read tile coordinates `R0` to `v` and reads no fresh tile coordinate, the
failure piece `C.filter (pull ∈ F)` obeys the tile bound conditional on `cyl(R0, v)`. -/
theorem cyl_fail_le_of_fixed (E : TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T)
    (C : Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (hfix : ∀ ω ∈ C, ∀ c ∈ R0, E.pull ω c = v c)
    (hC : ResetGeom.dependsOnlyOn (Finset.univ \ E.freshReadCoords R0) C)
    (F : Finset (TileOmega P H T)) {b : ℝ}
    (hpos : 0 < (tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v))
    (hF : (tileP T).eventProb (F ∩ Replay.FiniteProductSpace.cylinder R0 v) ≤
      b * (tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v)) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (C.filter fun ω => E.pull ω ∈ F) ≤
      b * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb C := by
  rw [E.filter_pull_eq_pullFixed R0 v C hfix F]
  exact E.fixed_cyl_fail_le R0 v C hC F hpos hF

end TileFullEmbedding

/-- The `r = 0` flip coordinates of a set `Proc ⊆ U_phys` of previously processed sites. -/
def processedR0 {s l : ℕ} (T : TileConfig P H s l) (Proc : Finset (Torus3D H.L)) :
    Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)) :=
  (T.U_phys.attach.filter fun x => x.1 ∈ Proc).image
    fun x => TileCoord.phys x ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩

/-- The all-`false` fed value (`r = 0` flip of a processed site already consumed). -/
def falseFeed {s l : ℕ} (T : TileConfig P H s l) : TileOmega P H T
  | .slot _ => ⟨0, by have := T.hs_lt; omega⟩
  | .phys _ _ => false

lemma falseFeed_pos {s l : ℕ} (T : TileConfig P H s l) (Proc : Finset (Torus3D H.L)) :
    0 < (tileP T).eventProb (Replay.FiniteProductSpace.cylinder (processedR0 T Proc) (falseFeed T)) := by
  refine eventProb_cylinder_pos _ _ _ fun c hc => ?_
  simp only [processedR0, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at hc
  obtain ⟨x, _, rfl⟩ := hc
  change 0 < Replay.flipStepWeight P.q (s + 0) false
  unfold Replay.flipStepWeight Replay.flipProb
  simp only [Bool.false_eq_true, ↓reduceIte]
  have : 0 ≤ Real.sqrt ((1 - P.q ^ (s + 0)) / (1 - P.q ^ (s + 0 + 1))) := Real.sqrt_nonneg _
  linarith

end TileFixed

/-! ## Field shape with fed coordinates -/

section FieldShapesFixed

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}

/-- Failure piece with fed coordinates `R0 a ↦ v a`. -/
def tileFailPieceFixed {α : Type} (C : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)) {j : ℕ}
    (l : α → ℕ) (T : ∀ a, TileConfig P H j (l a))
    (E : ∀ a, TileFullEmbedding P H PrivCoord PrivVal P_priv (T a))
    (R0 : ∀ a, Finset (TileCoord H.L (T a).numSlots (T a).U_phys (H.m - j)))
    (v : ∀ a, TileOmega P H (T a))
    (st0 : α → GlobalStageState H.L) (initSign : α → Torus3D H.L → Bool) (A_pass : ℝ) (a : α) :
    Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  (C a).filter fun ω =>
    (E a).pullFixed (R0 a) (v a) ω ∈ tileNumFailEvent (T a) (st0 a) (initSign a) A_pass

/-- **`ordNumFail_cyl` probability clause, cross-colour version.** The history may read the fed
coordinates (the `r = 0` flips of processed sites). It must not read the fresh ones, and the
per-tile bound is required conditionally on the fed cylinder. -/
theorem tileFailPieceFixed_prob_le {α : Type} (A : Finset α)
    (C : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)) {j : ℕ}
    (l : α → ℕ) (T : ∀ a, TileConfig P H j (l a))
    (E : ∀ a, TileFullEmbedding P H PrivCoord PrivVal P_priv (T a))
    (R0 : ∀ a, Finset (TileCoord H.L (T a).numSlots (T a).U_phys (H.m - j)))
    (v : ∀ a, TileOmega P H (T a))
    (st0 : α → GlobalStageState H.L) (initSign : α → Torus3D H.L → Bool) (A_pass : ℝ) {b : ℝ}
    (hfresh : ∀ a ∈ A,
      ResetGeom.dependsOnlyOn (Finset.univ \ (E a).freshReadCoords (R0 a)) (C a))
    (hpos : ∀ a ∈ A,
      0 < (tileP (T a)).eventProb (Replay.FiniteProductSpace.cylinder (R0 a) (v a)))
    (htile : ∀ a ∈ A,
      (tileP (T a)).eventProb (tileNumFailEvent (T a) (st0 a) (initSign a) A_pass ∩
          Replay.FiniteProductSpace.cylinder (R0 a) (v a)) ≤
        b * (tileP (T a)).eventProb (Replay.FiniteProductSpace.cylinder (R0 a) (v a))) :
    ∀ a ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (tileFailPieceFixed C l T E R0 v st0 initSign A_pass a) ≤
      b * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a) :=
  fun a ha => (E a).fixed_cyl_fail_le (R0 a) (v a) (C a) (hfresh a ha) _ (hpos a ha) (htile a ha)

/-- Support clause for `A.biUnion (tileFailPieceFixed …)`. -/
theorem tileFailPieceFixed_biUnion_dependsOnlyOn {α : Type} (A : Finset α)
    (C : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)) {j : ℕ}
    (l : α → ℕ) (T : ∀ a, TileConfig P H j (l a))
    (E : ∀ a, TileFullEmbedding P H PrivCoord PrivVal P_priv (T a))
    (R0 : ∀ a, Finset (TileCoord H.L (T a).numSlots (T a).U_phys (H.m - j)))
    (v : ∀ a, TileOmega P H (T a))
    (st0 : α → GlobalStageState H.L) (initSign : α → Torus3D H.L → Bool) (A_pass : ℝ)
    {Sp : Finset (FullCoord H.L H.m PrivCoord)}
    (hC : ∀ a ∈ A, ResetGeom.dependsOnlyOn Sp (C a)) (hR : ∀ a ∈ A, (E a).readCoords ⊆ Sp) :
    ResetGeom.dependsOnlyOn Sp (A.biUnion (tileFailPieceFixed C l T E R0 v st0 initSign A_pass)) :=
  dependsOnlyOn_biUnion A fun a ha => (E a).fixed_dependsOnlyOn_filter (R0 a) (v a) (hR a ha) (hC a ha) _

/-- **`ordNumFail_cyl` probability clause, cross-colour version, for the unmodified pieces
`tileFailPiece` of `GapAProb`**. The history cylinder `C a` may read (and then must fix to
`v a`) the tile coordinates `R0 a`, e.g. the `r = 0` flips of sites processed by earlier-colour
tiles. It must not read the fresh ones, and the per-tile bound is required conditionally on
`cyl(R0 a, v a)`. -/
theorem tileFailPiece_prob_le_of_fixed {α : Type} (A : Finset α)
    (C : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)) {j : ℕ}
    (l : α → ℕ) (T : ∀ a, TileConfig P H j (l a))
    (E : ∀ a, TileFullEmbedding P H PrivCoord PrivVal P_priv (T a))
    (R0 : ∀ a, Finset (TileCoord H.L (T a).numSlots (T a).U_phys (H.m - j)))
    (v : ∀ a, TileOmega P H (T a))
    (st0 : α → GlobalStageState H.L) (initSign : α → Torus3D H.L → Bool) (A_pass : ℝ) {b : ℝ}
    (hfix : ∀ a ∈ A, ∀ ω ∈ C a, ∀ c ∈ R0 a, (E a).pull ω c = v a c)
    (hfresh : ∀ a ∈ A,
      ResetGeom.dependsOnlyOn (Finset.univ \ (E a).freshReadCoords (R0 a)) (C a))
    (hpos : ∀ a ∈ A,
      0 < (tileP (T a)).eventProb (Replay.FiniteProductSpace.cylinder (R0 a) (v a)))
    (htile : ∀ a ∈ A,
      (tileP (T a)).eventProb (tileNumFailEvent (T a) (st0 a) (initSign a) A_pass ∩
          Replay.FiniteProductSpace.cylinder (R0 a) (v a)) ≤
        b * (tileP (T a)).eventProb (Replay.FiniteProductSpace.cylinder (R0 a) (v a))) :
    ∀ a ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (tileFailPiece C l T E st0 initSign A_pass a) ≤
      b * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a) :=
  fun a ha => (E a).cyl_fail_le_of_fixed (R0 a) (v a) (C a) (hfix a ha) (hfresh a ha) _
    (hpos a ha) (htile a ha)

end FieldShapesFixed

end

end Anderson3D.GapAProb
