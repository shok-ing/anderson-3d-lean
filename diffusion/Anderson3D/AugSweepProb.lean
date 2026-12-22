import Anderson3D.AugSweepFin
import Anderson3D.AugSweepObs
import Anderson3D.AugRunFull

/-!
# The augmented sweep, part 29: the estimate at small clocks

Section 5.4 of the diffusion paper.

* `mean_sum`: the mean of a weighted number of bad tiles.
* `kapB b`: the identity (`false`) or the complex conjugation (`true`). `tileBad`: the exceptional event of one tile.
* **`run_small`**: for `c` with `ViolRows c`, small slots and `FinTail`, below a clock threshold which depends on `c` and
  on the shapes only: at every late stage there is `Y ≥ 0` with mean at most `C t^60` such that at every sample all errors
  of the stage are at most `√(C² t^(2 a₂) + Y)`, with a diagonal whose entries are `0`, `1` or the phase of `A_x²`.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.GapA.Exec Anderson3D.GapAL
open Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

set_option linter.unusedSectionVars false

/-! ## Numbers and probability -/

lemma mean_sum {Coord : Type*} [Fintype Coord] [DecidableEq Coord] {Val : Coord → Type*} [∀ i, Fintype (Val i)]
    [∀ i, DecidableEq (Val i)] (Q : Replay.FiniteProductSpace Coord Val) {τ : Type*} [Fintype τ] [DecidableEq τ]
    (A : τ → Finset (∀ i, Val i)) {q : τ → ℝ} (hq : ∀ j, 0 ≤ q j) {p : ℝ} (h : ∀ j, Q.eventProb (A j) ≤ p) :
    ∑ ω, Q.prob ω * ∑ j ∈ Finset.univ.filter (fun j => ω ∈ A j), q j ≤ p * ∑ j, q j := by
  have e : ∀ ω, Q.prob ω * ∑ j ∈ Finset.univ.filter (fun j => ω ∈ A j), q j =
      ∑ j, q j * if ω ∈ A j then Q.prob ω else 0 := fun ω => by
    rw [Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  simp only [e]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, mul_comm]
  exact mul_le_mul_of_nonneg_right (h j) (hq j)

lemma card_torus (L : ℕ) [NeZero L] : (Fintype.card (Torus3D L) : ℝ) = (L : ℝ) ^ 3 := by
  have : Fintype.card (Torus3D L) = L ^ 3 := by simp [Torus3D, ZMod.card]
  rw [this]; push_cast; rfl

/-- The constant of the estimate at small clocks. -/
def cSm (k : ℕ) (C Ct : ℝ) : ℝ :=
  20 * cDet k C ^ 7 * (Real.sqrt (k + 1) * (32 * (k + 1) * C ^ 2 + 3 * C ^ 3) +
    cExt k C * Real.sqrt (cTil (2 * k + 2) Ct (2 * k + 2)) + Real.sqrt ((2 * k + 1) * C))

/-- The bound for one sample in the form `K √(t^(2 a₂) + S / N) √N`. -/
lemma small_num {k : ℕ} {C Ct N t S l a₂ : ℝ} (hC : 1 ≤ C) (hCt : 0 ≤ cTil (2 * k + 2) Ct (2 * k + 2)) (hN : 0 < N)
    (ht : 0 < t) (hS : 0 ≤ S) (hl : l ≤ (2 * k + 1) * (C * t ^ (2 * a₂) * N)) (hD : 1 ≤ cDet k C) :
    20 * cDet k C ^ 7 * (Real.sqrt ((k + 1) * N) * (32 * (k + 1) * C ^ 2 * t ^ a₂ + 3 * C ^ 3 * t ^ a₂) +
      cExt k C * Real.sqrt (cTil (2 * k + 2) Ct (2 * k + 2) * (N * t ^ (2 * a₂) + S)) + Real.sqrt l) ≤
      cSm k C Ct * Real.sqrt (t ^ (2 * a₂) + S / N) * Real.sqrt N := by
  have hC0 : 0 < C := by linarith
  set Z := t ^ (2 * a₂) + S / N with hZ
  have h0 : 0 ≤ t ^ (2 * a₂) := by positivity
  have h1 : 0 ≤ S / N := by positivity
  have hZN : N * t ^ (2 * a₂) + S = Z * N := by rw [hZ]; field_simp
  have h2 : t ^ a₂ ≤ Real.sqrt Z := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    have e : a₂ * ((2 : ℕ) : ℝ) = 2 * a₂ := by push_cast; ring
    rw [e]; linarith
  have h3 : Real.sqrt l ≤ Real.sqrt ((2 * k + 1) * C) * (Real.sqrt Z * Real.sqrt N) := by
    rw [← Real.sqrt_mul (by positivity) N, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt (hl.trans ?_)
    have h4 : t ^ (2 * a₂) * N ≤ Z * N := mul_le_mul_of_nonneg_right (by linarith) hN.le
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (2 * (k : ℝ) + 1) * C by positivity)
    calc _ = (2 * (k : ℝ) + 1) * C * (t ^ (2 * a₂) * N) := by ring
      _ ≤ _ := h5
  have hE := cExt_pos hC k
  rw [hZN, Real.sqrt_mul hCt, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Z), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  have h6 : Real.sqrt (k + 1) * Real.sqrt N * (32 * (k + 1) * C ^ 2 * t ^ a₂ + 3 * C ^ 3 * t ^ a₂) ≤
      Real.sqrt (k + 1) * (32 * (k + 1) * C ^ 2 + 3 * C ^ 3) * (Real.sqrt Z * Real.sqrt N) := by
    have h7 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Real.sqrt (k + 1) * Real.sqrt N * (32 * (k + 1) * C ^ 2 + 3 * C ^ 3) by
      positivity)
    calc _ = Real.sqrt (k + 1) * Real.sqrt N * (32 * (k + 1) * C ^ 2 + 3 * C ^ 3) * t ^ a₂ := by ring
      _ ≤ _ := h7
      _ = _ := by ring
  unfold cSm
  have h8 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h6 (le_refl (cExt k C *
    (Real.sqrt (cTil (2 * k + 2) Ct (2 * k + 2)) * (Real.sqrt Z * Real.sqrt N))))) h3)
    (show 0 ≤ 20 * cDet k C ^ 7 by positivity)
  refine h8.trans (le_of_eq ?_)
  ring

/-- The identity or the conjugation. -/
def kapB (b : Bool) : ℂ →+* ℂ := if b then starRingEnd ℂ else RingHom.id ℂ

lemma kapB_or (b : Bool) : (∀ z, kapB b z = z) ∨ ∀ z, kapB b z = star z := by
  cases b
  · exact Or.inl fun _ => rfl
  · exact Or.inr fun _ => rfl

section Tile

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}

open Classical in
/-- **The exceptional event of the tile `j`**: a failure of its first trial, or a large record of its first trial, for `|g|²`
or for `g²`. -/
def tileBad {k : ℕ} (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
    (s : Fin H.m) (sh : Fin k → Diffu.Shape)
    (acc : ℕ → FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT)
    (j : Fin (sched F A_pass signOf s).order.length) : Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  badAt F A_pass signOf s j j.2 (acc j) ∪
    (evAt F A_pass signOf s j j.2 (acc j) (recEv F A_pass signOf s j j.2 (kapB false) (Ust sh) bit
      (tBox I s (Ust sh) ((sched F A_pass signOf s).order[j.1]))) ∪
    evAt F A_pass signOf s j j.2 (acc j) (recEv F A_pass signOf s j j.2 (kapB true) (Ust sh) bit
      (tBox I s (Ust sh) ((sched F A_pass signOf s).order[j.1]))))

variable {F : SeedFam P_priv I pSite} {A_pass C_pre : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
  {s : Fin H.m} {k : ℕ} {sh : Fin k → Diffu.Shape}
  {acc : ℕ → FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT}

/-- The size of `Q_0` of the tile at position `j`. -/
def tileQ (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
    (j : Fin (sched F A_pass signOf s).order.length) : ℝ :=
  ((I.cfg s ((sched F A_pass signOf s).order[j.1]) false).Q_0.card : ℝ)

lemma tileQ_sum (htq : H.clock s ≤ schedTstar I.B) : ∑ j, tileQ F A_pass signOf s j ≤ 4096 * (H.L : ℝ) ^ 3 := by
  have hov : ∀ x, (Finset.univ.filter fun j : Fin (sched F A_pass signOf s).order.length =>
      x ∈ (I.cfg s ((sched F A_pass signOf s).order[j.1]) false).Q_0).card ≤ 4096 := fun x => by
    refine le_trans ?_ (Q0_overlap I s htq false x)
    refine Finset.card_le_card_of_injOn (fun j => (sched F A_pass signOf s).order[j.1]) (fun j hj => ?_)
      (fun j _ j' _ e => Fin.ext ((colourOrder_nodup (I.color s)).getElem_inj_iff.1 e))
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩
  have := sum_card_le (Q := fun j : Fin (sched F A_pass signOf s).order.length =>
    (I.cfg s ((sched F A_pass signOf s).order[j.1]) false).Q_0) hov
  rw [← card_torus]; unfold tileQ; exact_mod_cast this

lemma tileBox_card (j : Fin (sched F A_pass signOf s).order.length) :
    ((tBox I s (Ust sh) ((sched F A_pass signOf s).order[j.1])).card : ℝ) ≤
      geoC I.B * (2 * k + 2) * H.clock s ^ (-40 : ℝ) := by
  have h1 := box_card (ust_geo (L := H.L) sh).ne (ust_cols sh) (I.cfg s ((sched F A_pass signOf s).order[j.1]) false).Q_0
  have h2 := (tileGeo_sched I s ((sched F A_pass signOf s).order[j.1]) false).Q0_card
  have h3 : ((tBox I s (Ust sh) ((sched F A_pass signOf s).order[j.1])).card : ℝ) ≤
      (I.cfg s ((sched F A_pass signOf s).order[j.1]) false).Q_0.card * (2 * k + 2) := by exact_mod_cast h1
  refine h3.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_))
  change geoC I.B * H.clock s ^ (-40 : ℝ) * _ = _
  ring

/-- **The probability of the exceptional event of a tile**, from the bounds of its parts. -/
lemma tileBad_prob {p₁ p₂ : ℝ} (j : Fin (sched F A_pass signOf s).order.length)
    (h1 : (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
      (badAt F A_pass signOf s j j.2 (acc j)) ≤ p₁)
    (h2 : ∀ e : Bool, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
      (evAt F A_pass signOf s j j.2 (acc j) (recEv F A_pass signOf s j j.2 (kapB e) (Ust sh) bit
        (tBox I s (Ust sh) ((sched F A_pass signOf s).order[j.1])))) ≤ p₂) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
      (tileBad F A_pass signOf s sh acc j) ≤ p₁ + 2 * p₂ := by
  unfold tileBad
  refine (Anderson3D.OrdinaryTile.GapAPass.eventProb_union_le' _ _ _).trans ?_
  have h3 := add_le_add h1 ((Anderson3D.OrdinaryTile.GapAPass.eventProb_union_le' _ _ _).trans (add_le_add (h2 false) (h2 true)))
  refine h3.trans (le_of_eq ?_)
  ring

open Classical in
/-- `t^-40` times the sizes of the bad tiles of a sample. -/
def badSum (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
    (s : Fin H.m) (sh : Fin k → Diffu.Shape)
    (acc : ℕ → FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) : ℝ :=
  H.clock s ^ (-40 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j => ω ∈ tileBad F A_pass signOf s sh acc j), tileQ F A_pass signOf s j

lemma badSum_nn (ω : FullOmega H.L H.m PrivCoord PrivVal) : 0 ≤ badSum F A_pass signOf s sh acc ω :=
  mul_nonneg (Real.rpow_nonneg (H.clock_pos _).le _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

/-- **The mean of the bad tiles.** -/
lemma badSum_mean (htq : H.clock s ≤ schedTstar I.B) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ j, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
      (tileBad F A_pass signOf s sh acc j) ≤ p) :
    ∑ ω, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob ω * badSum F A_pass signOf s sh acc ω ≤
      H.clock s ^ (-40 : ℝ) * (p * (4096 * (H.L : ℝ) ^ 3)) := by
  classical
  have h1 := mean_sum (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv)
    (tileBad F A_pass signOf s sh acc) (q := tileQ F A_pass signOf s) (fun j => Nat.cast_nonneg _) hp
  have h2 : ∀ ω, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob ω *
      badSum F A_pass signOf s sh acc ω = H.clock s ^ (-40 : ℝ) *
        ((fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).prob ω *
          ∑ j ∈ Finset.univ.filter (fun j => ω ∈ tileBad F A_pass signOf s sh acc j), tileQ F A_pass signOf s j) := fun ω => by
    unfold badSum; rw [mul_left_comm]
  simp only [h2]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (tileQ_sum htq) hp0))
    (Real.rpow_nonneg (H.clock_pos _).le _)

/-- The phases allowed for the diagonal. -/
def PhaseV {L : ℕ} [NeZero L] (st : GlobalStageState L) (V : Torus3D L → ℂ) : Prop :=
  ∀ x, V x = 0 ∨ V x = 1 ∨ V x = st.siteA x ^ 2 / (‖st.siteA x‖ : ℂ) ^ 2

/-- **One sample**: all errors of the stage, from the data of the run and the links of the tiles. -/
theorem sample_err {st : FullOmega H.L H.m PrivCoord PrivVal → GlobalStageState H.L} {st' : GlobalStageState H.L}
    {d : FullOmega H.L H.m PrivCoord PrivVal → ∀ k, TileDecision (sched F A_pass signOf s) k}
    {atom : Fin (sched F A_pass signOf s).order.length → FullOmega H.L H.m PrivCoord PrivVal →
      Finset (FullOmega H.L H.m PrivCoord PrivVal)}
    {fed : Fin (sched F A_pass signOf s).order.length → FullOmega H.L H.m PrivCoord PrivVal → Finset (Torus3D H.L)}
    (hL : ∀ j : Fin (sched F A_pass signOf s).order.length, TileLink F A_pass C_pre signOf s j j.2 (acc j) d (atom j) (fed j))
    {ω : FullOmega H.L H.m PrivCoord PrivVal}
    (hacc : ∀ j : Fin (sched F A_pass signOf s).order.length, acc j ω = prefixAccM (sched F A_pass signOf s) ω (d ω) (st ω) j) {C Ct : ℝ} (hCt : 1 ≤ Ct)
    (hR : RunSweep C (H.clock s ^ rateExp) (sched F A_pass signOf s) ω (d ω) (st ω) st') (hrm : RemovedLe C (st ω) st')
    (hT : CommittedAll (TrialTails Ct) (sched F A_pass signOf s) ω (d ω) (st ω))
    (hout : OutSmall Ct (rhoSh sh) (H.clock s)) (htq : H.clock s ≤ schedTstar I.B) :
    ∃ W : Torus3D H.L → ℂ, PhaseV (st ω) W ∧ StageErrV P.q (H.clock s) (recOf (st ω)) (recOf st') sh W
      (cSm k C Ct * Real.sqrt (H.clock s ^ (2 * rateExp) + badSum F A_pass signOf s sh acc ω / (H.L : ℝ) ^ 3)) := by
  classical
  have hC := hR.bdry.one
  have t0 := H.clock_pos s.val
  have l0 := H.clock_le_one s.val
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hTil : 0 ≤ cTil (2 * k + 2) Ct (2 * k + 2) := by unfold cTil; positivity
  have hD : 1 ≤ cDet k C := by
    have h1 : 1 ≤ cSt k C := by simpa using cSt_le (k := k) hC (show 0 ≤ 4 by norm_num)
    have h2 := cExt_pos hC k
    unfold cDet
    have h3 : 0 ≤ 2 * C * cSt k C * cExt k C := by positivity
    have h4 : 0 ≤ C ^ 3 := by positivity
    linarith
  have hK0 : 0 ≤ cSm k C Ct := by
    have := cExt_pos hC k
    unfold cSm; positivity
  have hclk := hR.clock
  have hL0 : (0 : ℝ) < H.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne H.L)
  have hN0 : (0 : ℝ) < (H.L : ℝ) ^ 3 := by positivity
  have hS0 := badSum_nn (F := F) (A_pass := A_pass) (signOf := signOf) (s := s) (sh := sh) (acc := acc) ω
  have key : ∀ e : Bool, ∃ W : Torus3D H.L → ℂ, PhaseV (st ω) W ∧ (e = true → W = fun _ => 1) ∧
      IsUnit (1 - (P.w : ℂ) • (Kk (recOf (st ω)).a (obsN (kapB e) (recOf (st ω)) (H.clock s)) * Matrix.diagonal W)).det ∧
      ∀ φ : Torus3D H.L ⊕ Mix H.L k → ℂ, (∀ i, ‖φ i‖ ≤ 1) →
        vecNorm (dlt (kapB e) (recOf (st ω)) (recOf st') sh (H.clock s) W P.w φ) ≤
          cSm k C Ct * Real.sqrt (H.clock s ^ (2 * rateExp) + badSum F A_pass signOf s sh acc ω / (H.L : ℝ) ^ 3) *
            Real.sqrt ((H.L : ℝ) ^ 3) := fun e => by
    have iso : ∀ w, ‖kapB e w‖ = ‖w‖ := fun w => by
      rcases kapB_or e with h1 | h1 <;> rw [h1]
      exact norm_star w
    have hj : ∀ f : Stk (Torus3D H.L) (Mix H.L k) → ℂ, (∀ i, ‖f i‖ ≤ 1) →
        vecNorm (recAll (kapB e) sh (sched F A_pass signOf s) ω (d ω) (st ω) *ᵥ f) ≤
          Real.sqrt (cTil (2 * k + 2) Ct (2 * k + 2) *
            ((H.L : ℝ) ^ 3 * H.clock s ^ (2 * rateExp) + badSum F A_pass signOf s sh acc ω)) := fun f hf => by
      have h1 := tiles_sq (κ := kapB e) (bit := bit)
        (bad := Finset.univ.filter fun j => ω ∈ tileBad F A_pass signOf s sh acc j) hR.comm hT iso
        (ust_stack sh) (ust_geo sh) hCt hout (ust_bit sh) (ust_cols sh) htq (fun j hj => by
          have hj' : ω ∉ tileBad F A_pass signOf s sh acc j := fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          unfold tileBad at hj'
          refine link_good (hL j) (hacc j) (fun h => hj' (Finset.mem_union_left _ h)) fun h =>
            hj' (Finset.mem_union_right _ ?_)
          cases e
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ h) hf
      rw [card_torus] at h1
      refine Real.sqrt_le_sqrt (h1.trans (le_of_eq ?_))
      rfl
    obtain ⟨W, -, w2, w3, w4, w5⟩ := sweep_det hR (kapB_or e) sh hj
    rw [hclk] at w4 w5
    refine ⟨W, fun x => ?_, fun he => w2 fun w => by rw [he]; rfl, w4, fun φ hφ => (w5 φ hφ).trans ?_⟩
    · have hA : datA (H.clock s) ((st ω).site x) = (st ω).siteA x := by
        unfold datA GlobalStageState.siteA; rw [hR.clock]
      have h1 := w3 x
      rwa [hA] at h1
    · have hcs : (Fintype.card (Torus3D H.L ⊕ Mix H.L k) : ℝ) = (k + 1) * (H.L : ℝ) ^ 3 := by
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; rw [card_torus]; ring
      rw [hcs]
      refine small_num hC hTil hN0 t0 hS0 ?_ hD
      have h1 := lost_card (r := recOf (st ω)) (r' := recOf st') sh
      have h2 := hrm.card
      rw [hclk] at h2
      have h3 : ((liveO (recOf (st ω)) sh \ liveO (recOf st') sh).card : ℝ) ≤
          (2 * k + 1) * (((st ω).activeSet \ st'.activeSet).card : ℝ) := by exact_mod_cast h1
      refine h3.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity))
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) hN0.le
      refine Real.rpow_le_rpow_of_exponent_ge t0 l0 ?_
      unfold rateExp Freedman.aStarPar Freedman.sPar Freedman.uPar; norm_num
  obtain ⟨W₁, -, w1, d1, v1⟩ := key true
  obtain ⟨W, hW, -, d2, v2⟩ := key false
  rw [w1 rfl] at d1 v1
  exact ⟨W, hW, stageErrV_of_ends (padded_recOf hR.bdry.hL (st ω)) (padded_recOf hR.bdry.hL st') P.hq0.le P.hq_lt1.le
    (by positivity) d1 d2 v1 v2⟩

end Tile

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {c : Consts4 ha hab hb}

/-- **The estimate at small clocks.** -/
theorem run_small (V : ViolRows c) (hsm : SmallSlots c) {Ct : ℝ} (hCt : 1 ≤ Ct) (hT : FinTail Ct c.k) {k : ℕ}
    (sh : Fin k → Diffu.Shape) :
    ∃ C t₀ : ℝ, 1 ≤ C ∧ 0 < t₀ ∧ ∀ (z : Hz c.k) {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ}
      {n₀ : ReplayNode z.H.L z.P.Nc z.H.m → ℕ} (G₀ : DagRow z (stdT c.k c.D z) N n₀)
      (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS) (n : ℕ) (hn : n + 1 ≤ z.H.m), 1 ≤ n →
      z.H.clock n ^ Freedman.aPar < z.H.lam → z.H.clock n ≤ t₀ → ∀ E ∈ Ioo z.P.u z.P.v, E ∉ excE V z G₀ G →
      ∃ Y : z.Om → ℝ, (∀ ω, 0 ≤ Y ω) ∧
        ∑ ω, (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).prob ω * Y ω ≤
          C * z.H.clock n ^ (60 : ℝ) ∧
        ∀ ω, ∃ W : Torus3D z.H.L → ℂ, PhaseV ((runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E) W ∧
          StageErrV z.P.q (z.H.clock n) (recOf ((runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E))
            (recOf ((runOf (V.rows z) G ω (n + 1) hn).state E)) sh W
            (Real.sqrt (C ^ 2 * z.H.clock n ^ (2 * rateExp) + Y ω)) := by
  obtain ⟨C, t₁, hC, ht₁, hrun⟩ := run_runSweep V
  obtain ⟨Cb, hCb, hlink⟩ := run_tileLink V hsm
  have hgeo1 : 1 ≤ geoC Freedman.BPar := (one_le_schedC _).trans (le_max_left _ _)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨t₂, ht₂, hrec⟩ := link_rec_prob (C_D := geoC Freedman.BPar * (2 * k + 2))
    (c := max 1 (tileC (refP c.k) c.C_pre (2 * k + 2) Freedman.BPar (2 * k + 2))) Freedman.BPar
    (one_le_mul_of_one_le_of_one_le hgeo1 (by linarith)) (le_max_left _ _)
  obtain ⟨Ce, hCe, hexp⟩ := exists_exp_pow 100 (k := Freedman.kPar / 10)
    (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num)
  obtain ⟨t₃, ht₃, hout⟩ : ∃ t₃ : ℝ, 0 < t₃ ∧ ∀ t, 0 < t → t ≤ t₃ → OutSmall Ct (rhoSh sh) t := by
    refine exists_thresh ?_
    filter_upwards [ev_mul 1 (δ := 1 / 4) (by norm_num), ev_mul (rhoSh sh) (δ := 1 / 2) (by norm_num),
      ev_mul (Ct ^ 4) (δ := 1 / 2) (by norm_num)] with t h1 h2 h3
    exact ⟨by linarith, h2.le, by linarith⟩
  set K := cSm k C Ct with hK
  have hK0 : 0 ≤ K := by
    have h1 := cExt_pos hC k
    have h2 : 0 ≤ cDet k C := by unfold cDet cSt; positivity
    rw [hK]; unfold cSm; positivity
  refine ⟨max 1 (max K (K ^ 2 * ((Cb + 2 * Ce) * 4096))), min (min t₁ t₂) (min t₃ (schedTstar Freedman.BPar)),
    le_max_left _ _, lt_min (lt_min ht₁ ht₂) (lt_min ht₃ (schedTstar_pos _)), ?_⟩
  intro z N n₀ G₀ G n hn hn1 hlate htt E hE hoff
  have q1 := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have q2 := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have q3 := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have q4 := htt.trans ((min_le_right _ _).trans (min_le_right _ _))
  have t0 := z.H.clock_pos n
  have l0 := z.H.clock_le_one n
  have hL0 : (0 : ℝ) < z.H.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne z.H.L)
  have hN0 : (0 : ℝ) < (z.H.L : ℝ) ^ 3 := by positivity
  obtain ⟨hL, -⟩ := hlink z G₀ G n hn E hE hoff
  have hprob : ∀ ω₀ : z.Om, ∀ j, (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).eventProb
      (tileBad (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩ sh
        (fun j => runAcc3 (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join
        (c.second z) G n hn E j) j) ≤ Cb * z.H.clock n ^ (100 : ℝ) + 2 * (Ce * z.H.clock n ^ (100 : ℝ)) := fun ω₀ j =>
    tileBad_prob (sh := sh) j (hL j.1 j.2).2 fun e => (hrec (hL j.1 j.2).1 rfl q2 (kapB_or e) (b := 2 * k + 2)
      (n₀ := 2 * k + 2) (ust_stack sh) (fun x => by rw [ust_bit, ite_eq_left rfl]; exact one_ne_zero) (ust_rows sh)
      (ust_cols sh) (le_max_right _ _) _ (tileBox_card j) ω₀).trans (hexp _ t0 l0)
  refine ⟨fun ω => K ^ 2 * (badSum (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩ sh
        (fun j => runAcc3 (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join
        (c.second z) G n hn E j) ω / (z.H.L : ℝ) ^ 3),
    fun ω => mul_nonneg (sq_nonneg _) (div_nonneg (badSum_nn ω) hN0.le), ?_, fun ω => ?_⟩
  · rcases isEmpty_or_nonempty z.Om with he | ⟨⟨ω₀⟩⟩
    · rw [Finset.univ_eq_empty, Finset.sum_empty]; positivity
    have h1 := badSum_mean q4 (by positivity) (hprob ω₀)
    have h2 : ∀ x y : ℝ, x * (K ^ 2 * (y / (z.H.L : ℝ) ^ 3)) = K ^ 2 / (z.H.L : ℝ) ^ 3 * (x * y) := fun x y => by ring
    simp only [h2]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have h5 : z.H.clock n ^ (-40 : ℝ) * z.H.clock n ^ (100 : ℝ) = z.H.clock n ^ (60 : ℝ) := by
      rw [← Real.rpow_add t0]; norm_num
    calc _ = K ^ 2 * ((Cb + 2 * Ce) * 4096) * (z.H.clock n ^ (-40 : ℝ) * z.H.clock n ^ (100 : ℝ)) := by field_simp
      _ = K ^ 2 * ((Cb + 2 * Ce) * 4096) * z.H.clock n ^ (60 : ℝ) := by rw [h5]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  · obtain ⟨hR, hrm⟩ := hrun z G₀ G n hn hn1 hlate q1 E hE hoff ω
    have hTω := hT z _ (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join (c.second z) G
      ω n hn E hE (excE_cuts V z G₀ G hoff ω (n + 1) hn)
    obtain ⟨W, hW, h1⟩ := sample_err (sh := sh)
      (st := fun ω => (runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E) (fun j => (hL j.1 j.2).1)
      (fun _ => rfl) hCt hR hrm hTω (hout _ t0 q3) q4
    refine ⟨W, hW, stageErrV_iff.2 ((stageErrV_iff.1 h1).trans (Real.le_sqrt_of_sq_le ?_))⟩
    have hS := div_nonneg (badSum_nn (F := privFam z.I) (A_pass := aPass3 c.k.Cin) (signOf := stageSign) (s := ⟨n, hn⟩)
      (sh := sh) (acc := fun j => runAcc3 (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join
        (c.second z) G n hn E j) ω) hN0.le
    rw [mul_pow, Real.sq_sqrt (add_nonneg (by positivity) hS), mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK0 ((le_max_left _ _).trans (le_max_right _ _)) 2)
      (by positivity)) le_rfl

end

end Anderson3D.AugSweep
