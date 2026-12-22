import Anderson3D.GapAProb
import Anderson3D.GapATileFail

/-!
# Part A, section 4: `ordNumFail`, its support and its cylinder covering from tile replay data

At a `prelimReset s y` node of `stageReplayDAG`, the replay
presents one ordinary tile trial per history cell `a ∈ A`: a history cylinder `C a`, a stage-`s`
tile configuration `T a` with entering state `st0 a` and sign vector `initSign a`, and the
embedding `E a` of the tile's seed coordinates into the full product space (A3,
`GapAProb.TileFullEmbedding`).  `OrdFailReplay … s y` packages these with

* `hcount`: along every sample the number of cells containing it equals the predecessor cell count
  of the DAG node (the replay's cut-count identity);
* `hpast` (**the named probabilistic input**): the history cylinder `C a` does not read the tile's
  own coordinates (fresh randomness per tile);
* `hC_supp`, `hR_supp`: locality in `B₁(y, t_{s+1}^{-11})`;
* `htile`: the single-tile bound `exp(-(1/2) t_s^{-k/10})`, which is supplied by
  `GapA.htile_of_prestate` (i.e. `GapA.tile_numFail_prob_of_prestate`) from the prestate conditions.

Then `R.event := ⋃_{a ∈ A} (C a ∩ {tile a fails})` is the ordinary numerical failure event and
`OrdFailReplay.event_supp` / `OrdFailReplay.event_cyl` are exactly the contract fields
`ordNumFail_supp` / `ordNumFail_cyl` with any `c ≤ (1/2) q^{k/10}` and `γ = k/10`.
-/

namespace Anderson3D.GapA

open scoped BigOperators
open Anderson3D
open Anderson3D.StageState
open Anderson3D.OrdinaryTile
open Anderson3D.Multiscale
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}

/-- Coordinate support of the ball `B₁(y, t_{s+1}^{-11})` (signs, flips, private seeds). -/
def ordBallSupp (H : HorizonConfig P) (privSite : PrivCoord → Torus3D H.L)
    (s : Fin H.m) (y : Torus3D H.L) : Finset (FullCoord H.L H.m PrivCoord) :=
  fullSpatialSupport (m := H.m) privSite
    (Finset.univ.filter fun u : Torus3D H.L =>
      (ResetGeom.torusL1Dist H.L y u : ℝ) ≤ (H.clock (s.val + 1)) ^ (-11 : ℝ))

/-- Tile replay data at the `prelimReset s y` node. -/
structure OrdFailReplay (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (privSite : PrivCoord → Torus3D H.L)
    (dagCuts : FullOmega H.L H.m PrivCoord PrivVal → ReplayNode H.L P.Nc H.m → Finset ℝ)
    (A_pass : ℝ) (s : Fin H.m) (y : Torus3D H.L) where
  α : Type
  instFin : Fintype α
  A : Finset α
  C : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)
  l : α → ℕ
  T : ∀ a, TileConfig P H s.val (l a)
  E : ∀ a, GapAProb.TileFullEmbedding P H PrivCoord PrivVal P_priv (T a)
  st0 : α → GlobalStageState H.L
  initSign : α → Torus3D H.L → Bool
  hcount : ∀ ω, (A.filter fun a => ω ∈ C a).card =
    Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
      (.prelimReset s y)).biUnion (dagCuts ω))
  hpast : ∀ a ∈ A, ResetGeom.dependsOnlyOn (Finset.univ \ (E a).readCoords) (C a)
  hC_supp : ∀ a ∈ A, ResetGeom.dependsOnlyOn (ordBallSupp H privSite s y) (C a)
  hR_supp : ∀ a ∈ A, (E a).readCoords ⊆ ordBallSupp H privSite s y
  htile : ∀ a ∈ A,
    (tileP (T a)).eventProb (tileNumFailEvent (T a) (st0 a) (initSign a) A_pass) ≤
      Real.exp (-((1 / 2 : ℝ) * (T a).t ^ (-(Freedman.kPar / 10))))

namespace OrdFailReplay

variable {privSite : PrivCoord → Torus3D H.L}
  {dagCuts : FullOmega H.L H.m PrivCoord PrivVal → ReplayNode H.L P.Nc H.m → Finset ℝ}
  {A_pass : ℝ} {s : Fin H.m} {y : Torus3D H.L}

/-- Failure piece of history cell `a`. -/
def piece (R : OrdFailReplay P H PrivCoord PrivVal P_priv privSite dagCuts A_pass s y) (a : R.α) :
    Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  GapAProb.tileFailPiece R.C R.l R.T R.E R.st0 R.initSign A_pass a

/-- The ordinary numerical failure event at `(s, y)`. -/
def event (R : OrdFailReplay P H PrivCoord PrivVal P_priv privSite dagCuts A_pass s y) :
    Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  R.A.biUnion R.piece

/-- Contract field `ordNumFail_supp`. -/
theorem event_supp (R : OrdFailReplay P H PrivCoord PrivVal P_priv privSite dagCuts A_pass s y) :
    ResetGeom.dependsOnlyOn (ordBallSupp H privSite s y) R.event :=
  GapAProb.tileFailPiece_biUnion_dependsOnlyOn R.A R.C R.l R.T R.E R.st0 R.initSign A_pass
    R.hC_supp R.hR_supp

/-- Contract field `ordNumFail_cyl`, with `γ = k/10` and any `c ≤ (1/2) q^γ`. -/
theorem event_cyl (R : OrdFailReplay P H PrivCoord PrivVal P_priv privSite dagCuts A_pass s y)
    {c γ : ℝ} (hγ : γ = Freedman.kPar / 10) (hc : c ≤ (1 / 2) * P.q ^ γ) :
    ∃ (α : Type) (_ : Fintype α) (A : Finset α)
      (C Fail : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)),
      (∀ ω, (A.filter fun a => ω ∈ C a).card =
        Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
          (.prelimReset s y)).biUnion (dagCuts ω))) ∧
      (∀ a ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (Fail a) ≤
        Real.exp (-c * (H.clock (s.val + 1)) ^ (-γ)) *
          (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a)) ∧
      R.event ⊆ A.biUnion Fail :=
  ⟨R.α, R.instFin, R.A, R.C, R.piece, R.hcount,
    GapAProb.tileFailPiece_prob_le_next s R.A R.C R.l R.T R.E R.st0 R.initSign A_pass hγ hc
      R.hpast R.htile,
    le_rfl⟩

end OrdFailReplay

/-- The failure exponent of the ordinary sweep: `γ = k/10`. -/
def ordFailExp : ℝ := Freedman.kPar / 10

/-- The failure rate of the ordinary sweep at stage-`s` tiles: `c = (1/2) q^{k/10}`. -/
def ordFailRate (q : ℝ) : ℝ := (1 / 2) * q ^ ordFailExp

lemma ordFailExp_pos : 0 < ordFailExp := by
  unfold ordFailExp Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num

lemma ordFailRate_pos {q : ℝ} (hq : 0 < q) : 0 < ordFailRate q := by
  unfold ordFailRate; have := Real.rpow_pos_of_pos hq ordFailExp; positivity

/-- **The single-tile bound `htile` from the prestate conditions** (`GapA.tile_numFail_prob_of_prestate`
applied to every history cell). -/
theorem htile_of_prestate (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile)
    (hGron : scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A * (22 + Real.log C_tile) * P.w < P.d_col / 4) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ 0 < lam_star ∧
      ∀ (H : HorizonConfig P) (s : ℕ) {α : Type} (A : Finset α) (l : α → ℕ)
        (T : ∀ a, TileConfig P H s (l a)) (st0 : α → GlobalStageState H.L)
        (initSign : α → Torus3D H.L → Bool),
        H.clock s ≤ t_star → H.lam ≤ lam_star →
        (∀ a ∈ A, (T a).B_cap ≤ B_cap ∧ (T a).C_tile = C_tile ∧ 1 ≤ (T a).numSlots ∧
          (∀ k < (T a).numSlots, ∀ ω : TileOmega P H (T a),
            (runTilePrefix (T a) (st0 a) (initSign a) A_pass k ω).stopped = false →
            TilePrestateCond P H (T a) A_pass C_pre (runTilePrefix (T a) (st0 a) (initSign a) A_pass k ω)) ∧
          (∀ i ∈ (T a).Q_test, i ∈ (initTileExecState (T a) (st0 a) (initSign a)).curSt.activeSet →
            TrialUpdates.weightedDefectS (tilePhysH (T a) (initTileExecState (T a) (st0 a) (initSign a)))
              (tileDiagU (T a) (initTileExecState (T a) (st0 a) (initSign a))) i ≤ C_pre * (T a).M0)) →
        ∀ a ∈ A,
          (tileP (T a)).eventProb (tileNumFailEvent (T a) (st0 a) (initSign a) A_pass) ≤
            Real.exp (-((1 / 2 : ℝ) * (T a).t ^ (-(Freedman.kPar / 10)))) := by
  obtain ⟨t_star, lam_star, ht, _, hlam, hmain⟩ :=
    tile_numFail_prob_of_prestate P B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron
  refine ⟨t_star, lam_star, ht, hlam, ?_⟩
  intro H s α A l T st0 initSign hts hl hcond a ha
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcond a ha
  exact hmain (T a) (st0 a) (initSign a) h1 h2 h3 hts hl h4 h5

end

end Anderson3D.GapA
