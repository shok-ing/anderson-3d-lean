import Anderson3D.PrefixLimInv
import Anderson3D.AugRunStoredBlk
import Anderson3D.PrefixGreenTile

/-!
# The port records converge

The port records of a trial contain the inverses of the deleted blocks `1 - K_VV` and `D_VV` (`PrefixGreen.jInc`, `lapInc`).
The stored run satisfies `StBlk` at the deleted ports of every step of a trial whose tests hold (`StoredEntry.stepBlk`): these
inverses are at most `4` and `X ^ 63`, `X = 1/t`. Hence the limits of the blocks are invertible.

* `isUnit_lim`, `tame_schur` : Schur corrections, over `ℝ` or `ℂ`;
* `BlkB` : the bounds of the two blocks in a chart, `blkB_of_stBlk` : from `StBlk`;
* `tame_chartJ`, `tame_chartR` : the increments of the records in one step, if the transfer matrix, the weights and the discrete
  data of the step converge;
* `tame_shapeJ`, `tame_shapeR` : the records after `n` steps. Together with `PrefixGreen.tameOn_tests` this is the convergence of the
  three tested norms.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.PrefixTree Anderson3D.PrefixGreen
open Anderson3D.GapTrans Anderson3D.AugSweep
open AndersonTools

noncomputable section

section Field

variable {𝕜 : Type*} [NormedField 𝕜] [ProperSpace 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [ProperSpace 𝕜] in
lemma continuousAt_inv_field {M : Matrix ι ι 𝕜} (h : IsUnit M.det) : ContinuousAt (fun M : Matrix ι ι 𝕜 => M⁻¹) M := by
  have h1 : (fun M : Matrix ι ι 𝕜 => M⁻¹) = fun M => (M.det)⁻¹ • M.adjugate := by
    funext M; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h1]
  exact ((Continuous.matrix_det continuous_id).continuousAt.inv₀ h.ne_zero).smul
    (Continuous.matrix_adjugate continuous_id).continuousAt

/-- **Invertibility passes to the limit** if the inverses are bounded, over any proper field. -/
theorem isUnit_lim {X : Type*} {l : Filter X} [NeBot l] {M : X → Matrix ι ι 𝕜} {M₀ : Matrix ι ι 𝕜} (hM : Tendsto M l (𝓝 M₀))
    {K : ℝ} (h : ∀ᶠ x in l, IsUnit (M x).det ∧ ∀ i j, ‖(M x)⁻¹ i j‖ ≤ K) : IsUnit M₀.det := by
  have hc : IsCompact {N : Matrix ι ι 𝕜 | ∀ i j, N i j ∈ Metric.closedBall (0 : 𝕜) K} := by
    have := isCompact_univ_pi (X := fun _ : ι => ι → 𝕜) fun _ : ι =>
      isCompact_univ_pi (X := fun _ : ι => 𝕜) fun _ : ι => isCompact_closedBall (0 : 𝕜) K
    refine this.of_isClosed_subset ?_ fun N hN i _ j _ => hN i j
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      Metric.isClosed_closedBall.preimage (continuous_id.matrix_elem i j)
  obtain ⟨R, hR⟩ := (hc.image (Continuous.matrix_det continuous_id)).isBounded.exists_norm_le
  have hdet := ((Continuous.matrix_det continuous_id).tendsto M₀).comp hM
  have h1 : ∀ᶠ x in l, 1 ≤ R * ‖(M x).det‖ := by
    filter_upwards [h] with x h2
    have h3 : ‖((M x)⁻¹).det‖ ≤ R := hR _ ⟨(M x)⁻¹, fun i j => by rw [mem_closedBall_zero_iff]; exact h2.2 i j, rfl⟩
    have h4 : ((M x)⁻¹).det * (M x).det = 1 := by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ h2.1, Matrix.det_one]
    calc (1 : ℝ) = ‖((M x)⁻¹).det‖ * ‖(M x).det‖ := by rw [← norm_mul, h4, norm_one]
      _ ≤ R * ‖(M x).det‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  have h2 : 1 ≤ R * ‖M₀.det‖ := ge_of_tendsto (hdet.norm.const_mul R) h1
  refine isUnit_iff_ne_zero.2 fun h => ?_
  rw [h, norm_zero, mul_zero] at h2
  linarith

/-- The block on `V`. -/
def blk (M : Matrix ι ι 𝕜) (V : Finset ι) : Matrix {v // v ∈ V} {v // v ∈ V} 𝕜 := Matrix.of fun x y => M x.1 y.1

omit [Fintype ι] in
/-- **Schur corrections are tame** if the blocks have bounded inverses. -/
theorem tame_schur {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} [∀ κ, NeBot (l κ)] {M A B : ℝ → X → Matrix ι ι 𝕜}
    (hM : TameOn l C M) (hA : TameOn l C A) (hB : TameOn l C B) (V : Finset ι)
    (h : ∀ κ ∈ C, ∃ K : ℝ, ∀ᶠ x in l κ, IsUnit (blk (M κ x) V).det ∧ ∀ i j, ‖(blk (M κ x) V)⁻¹ i j‖ ≤ K) :
    TameOn l C fun κ x => (schur (M κ x) (A κ x) (B κ x) V : ι → ι → 𝕜) := by
  refine (hM.prodMk (hA.prodMk hB)).map (g := fun p : Matrix ι ι 𝕜 × Matrix ι ι 𝕜 × Matrix ι ι 𝕜 =>
    (schur p.1 p.2.1 p.2.2 V : ι → ι → 𝕜)) fun κ hκ y hy => ?_
  obtain ⟨K, hK⟩ := h κ hκ
  have hc : Continuous fun p : Matrix ι ι 𝕜 × Matrix ι ι 𝕜 × Matrix ι ι 𝕜 => blk p.1 V :=
    continuous_matrix fun i j => continuous_fst.matrix_elem i.1 j.1
  have hu : IsUnit (blk y.1 V).det := isUnit_lim ((hc.tendsto y).comp hy) hK
  have hI : ContinuousAt (fun p : Matrix ι ι 𝕜 × Matrix ι ι 𝕜 × Matrix ι ι 𝕜 => (blk p.1 V)⁻¹) y :=
    ContinuousAt.comp (f := fun p : Matrix ι ι 𝕜 × Matrix ι ι 𝕜 × Matrix ι ι 𝕜 => blk p.1 V)
      (g := fun M : Matrix {v // v ∈ V} {v // v ∈ V} 𝕜 => M⁻¹) (continuousAt_inv_field hu) hc.continuousAt
  refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => ?_
  change ContinuousAt (fun p : Matrix ι ι 𝕜 × Matrix ι ι 𝕜 × Matrix ι ι 𝕜 => ∑ u : {v // v ∈ V}, ∑ v : {v // v ∈ V},
    p.2.1 a u.1 * (blk p.1 V)⁻¹ u v * p.2.2 v.1 b) y
  refine tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ => ?_
  exact (((continuous_fst.comp continuous_snd).matrix_elem a u.1).continuousAt.mul
    (continuousAt_pi.1 (continuousAt_pi.1 hI u) v)).mul ((continuous_snd.comp continuous_snd).matrix_elem v.1 b).continuousAt

end Field

/-! ## The blocks in a chart -/

section Chart

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bounds of the two deleted blocks in a chart. -/
structure BlkB (site : ι → Torus3D H.L) (bit : ι → Bool) (st : TileExecState P H T) (V : Finset ι) (K : ℝ) : Prop where
  kU : IsUnit (blk (1 - TrialUpdates.entryK (tAt site bit st)) V).det
  kB : ∀ i j, ‖(blk (1 - TrialUpdates.entryK (tAt site bit st)) V)⁻¹ i j‖ ≤ K
  dU : IsUnit (blk (TrialUpdates.graphLaplacian (wAt site bit st)) V).det
  dB : ∀ i j, ‖(blk (TrialUpdates.graphLaplacian (wAt site bit st)) V)⁻¹ i j‖ ≤ K

/-- The chart of a set of ports given by site and kind. -/
def selC (site : ι → Torus3D H.L) (bit : ι → Bool) (D : Torus3D H.L → Bool → Bool) : Finset ι :=
  Finset.univ.filter fun a => D (site a) (bit a) = true

/-- **Bounds in the chart** from the bounds along the stored run. -/
theorem blkB_of_stBlk {site : ι → Torus3D H.L} {bit : ι → Bool} (e : ι ≃ PortIdx T) (hs : ∀ a, portSite T (e a) = site a)
    (hb : ∀ a, portIsBit T (e a) = bit a) {st : TileExecState P H T} {D : Torus3D H.L → Bool → Bool} {X : ℝ}
    (h : StBlk T X st (selP T D)) : BlkB site bit st (selC site bit D) (max 4 (X ^ 63)) := by
  have hV : ∀ a, a ∈ selC site bit D ↔ e a ∈ selP T D := fun a => by simp [selC, selP, hs, hb]
  let f : {a // a ∈ selC site bit D} ≃ {a // a ∈ selP T D} := e.subtypeEquiv hV
  have hK : blk (1 - TrialUpdates.entryK (tAt site bit st)) (selC site bit D) = (kVV T st (selP T D)).submatrix f f := by
    ext a b
    rw [Matrix.submatrix_apply, kVV_apply]
    change (1 : Matrix ι ι ℂ) a.1 b.1 - TrialUpdates.entryK (tAt site bit st) a.1 b.1 =
      _ - TrialUpdates.entryK (tilePortT T st) (e a.1) (e b.1)
    rw [entryK_chart e hs hb, Matrix.one_apply, Matrix.one_apply]
    simp only [f.injective.eq_iff, Subtype.ext_iff]
  have hD : blk (TrialUpdates.graphLaplacian (wAt site bit st)) (selC site bit D) = (dVV T st (selP T D)).submatrix f f := by
    have h1 : wAt site bit st = fun a b => edgeW T st (e a) (e b) := by
      funext a b; exact (weight_chart e hs hb st a b).symm
    rw [h1, ← graphLaplacian_chart e]
    rfl
  constructor
  · rw [hK, Matrix.det_submatrix_equiv_self]; exact h.kU
  · intro i j
    rw [hK, Matrix.inv_submatrix_equiv, Matrix.submatrix_apply]
    exact (HeatScores.norm_entry_le_of_opNormLe h.kB _ _).trans (le_max_left _ _)
  · rw [hD, Matrix.det_submatrix_equiv_self]; exact h.dU
  · intro i j
    rw [hD, Matrix.inv_submatrix_equiv, Matrix.submatrix_apply, Real.norm_eq_abs]
    exact (h.dB _ _).trans (le_max_right _ _)

end Chart

/-! ## One step -/

section Step

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} [∀ κ, NeBot (l κ)] {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {s j : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {site : ∀ κ x, ι → Torus3D (H κ x).L} {bit : ι → Bool} {st st' : ∀ κ x, TileExecState (P κ x) (H κ x) (T κ x)}

/-- What the records read of a state converges: the transfer matrix, the weights, and which ports have mass. -/
structure TameSt (l : ℝ → Filter X) (C : Set ℝ) (site : ∀ κ x, ι → Torus3D (H κ x).L) (bit : ι → Bool)
    (st : ∀ κ x, TileExecState (P κ x) (H κ x) (T κ x)) : Prop where
  t : TameOn l C fun κ x => tAt (site κ x) bit (st κ x)
  p : TameOn l C fun κ x => pAt (site κ x) bit (st κ x)
  m : StableOn l C fun κ x (a : ι) => decide (0 < massAt (st κ x) (site κ x a) (bit a))

omit [∀ κ, NeBot (l κ)] [Fintype ι] [DecidableEq ι] in
lemma TameSt.mono {C' : Set ℝ} (hC : C' ⊆ C) (h : TameSt l C site bit st) : TameSt l C' site bit st :=
  ⟨h.t.mono hC, h.p.mono hC, h.m.mono hC⟩

omit [∀ κ, NeBot (l κ)] [Fintype ι] [DecidableEq ι] in
lemma TameSt.k (h : TameSt l C site bit st) : TameOn l C fun κ x => TrialUpdates.entryK (tAt (site κ x) bit (st κ x)) :=
  h.t.map_continuous (g := fun M : Matrix ι ι ℂ => TrialUpdates.entryK M)
    (continuous_matrix fun a b => (continuous_id.matrix_elem a b).pow 2)

omit [∀ κ, NeBot (l κ)] [Fintype ι] [DecidableEq ι] in
lemma TameSt.w (h : TameSt l C site bit st) : TameOn l C fun κ x => (Matrix.of (wAt (site κ x) bit (st κ x)) : Matrix ι ι ℝ) :=
  (h.t.prodMk h.p).map_continuous (g := fun z : Matrix ι ι ℂ × (ι → ℝ) =>
      (Matrix.of fun a b => z.2 a * z.2 b * TrialUpdates.entryF z.1 a b : Matrix ι ι ℝ))
    (continuous_matrix fun a b => (((continuous_apply a).comp continuous_snd).mul ((continuous_apply b).comp continuous_snd)).mul
      ((continuous_fst.matrix_elem a b).norm.pow 2))

omit [DecidableEq ι] in
lemma continuous_graphLaplacian [DecidableEq ι] :
    Continuous fun w : Matrix ι ι ℝ => TrialUpdates.graphLaplacian fun a b => w a b := by
  refine continuous_matrix fun a b => ?_
  unfold TrialUpdates.graphLaplacian
  split_ifs
  · refine continuous_finsetSum _ fun u _ => ?_
    split_ifs
    · exact continuous_const
    · exact continuous_id.matrix_elem a u
  · exact (continuous_id.matrix_elem a b).neg

omit [∀ κ, NeBot (l κ)] [Fintype ι] [DecidableEq ι] in
open Classical in
lemma stable_alive (h : TameSt l C site bit st') (V : Finset ι) :
    StableOn l C fun κ x (a b : ι) => decide (alive (site κ x) bit (st' κ x) V a b) :=
  (h.m.map fun m (a b : ι) => m a && m b && decide (a ∉ V) && decide (b ∉ V)).congr fun κ _ =>
    Eventually.of_forall fun x => by
      funext a b
      rw [Bool.eq_iff_iff]
      refine Iff.trans ?_ decide_eq_true_iff.symm
      unfold alive
      simp only [Bool.and_eq_true, decide_eq_true_iff, and_assoc]

open Classical in
omit [∀ κ, NeBot (l κ)] [DecidableEq ι] in
/-- A matrix cut by a stable condition. -/
lemma tame_cond {𝕜 : Type*} [Zero 𝕜] [TopologicalSpace 𝕜] {p : ℝ → X → ι → ι → Prop} {F : ℝ → X → Matrix ι ι 𝕜}
    (hp : StableOn l C fun κ x (a b : ι) => decide (p κ x a b)) (hF : TameOn l C F) :
    TameOn l C fun κ x => (Matrix.of fun a b => if p κ x a b then F κ x a b else 0 : Matrix ι ι 𝕜) := by
  refine ((hp.tame.prodMk hF).map_continuous (g := fun z : (ι → ι → Bool) × Matrix ι ι 𝕜 =>
    (Matrix.of fun a b => if z.1 a b then z.2 a b else 0 : Matrix ι ι 𝕜)) ?_).congr fun κ _ => Eventually.of_forall fun x => ?_
  · refine continuous_matrix fun a b => ?_
    have h1 : Continuous fun z : Bool × 𝕜 => if z.1 then z.2 else 0 := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      have h2 : ∀ᶠ z' in 𝓝 z, z'.1 = z.1 :=
        (continuous_fst.tendsto z).eventually (IsOpen.mem_nhds (isOpen_discrete {z.1}) rfl)
      cases hz : z.1
      · refine (continuousAt_const (y := (0 : 𝕜))).congr (h2.mono fun z' h => ?_)
        dsimp only; rw [h, hz]; rfl
      · refine continuousAt_snd.congr (h2.mono fun z' h => ?_)
        dsimp only; rw [h, hz]; rfl
    have h3 : Continuous fun z : (ι → ι → Bool) × Matrix ι ι 𝕜 => (z.1 a b, z.2 a b) :=
      ((continuous_apply_apply a b).comp continuous_fst).prodMk (continuous_snd.matrix_elem a b)
    exact h1.comp h3
  · ext a b; simp

/-- **The increment of `recJ`** converges. -/
theorem tame_jInc (h : TameSt l C site bit st) (h' : TameSt l C site bit st') (V : Finset ι)
    (hB : ∀ κ ∈ C, ∃ K : ℝ, ∀ᶠ x in l κ, BlkB (site κ x) bit (st κ x) V K) :
    TameOn l C fun κ x => jInc (site κ x) bit (st κ x) (st' κ x) V := by
  classical
  have h1 := tame_schur (h.k.map_continuous (continuous_const.sub continuous_id)) h.k h.k V
    fun κ hκ => (hB κ hκ).imp fun K hK => hK.mono fun x hx => ⟨hx.kU, hx.kB⟩
  have h2 : TameOn l C fun κ x => (TrialUpdates.entryK (tAt (site κ x) bit (st' κ x)) -
      TrialUpdates.entryK (tAt (site κ x) bit (st κ x))) - (Matrix.of (schur (1 - TrialUpdates.entryK (tAt (site κ x) bit (st κ x)))
        (TrialUpdates.entryK (tAt (site κ x) bit (st κ x))) (TrialUpdates.entryK (tAt (site κ x) bit (st κ x))) V) :
        Matrix ι ι ℂ) :=
    ((h'.k.prodMk h.k).prodMk h1).map_continuous
      (g := fun z : (Matrix ι ι ℂ × Matrix ι ι ℂ) × (ι → ι → ℂ) => z.1.1 - z.1.2 - (Matrix.of z.2 : Matrix ι ι ℂ))
      ((continuous_fst.fst.sub continuous_fst.snd).sub
        (continuous_matrix fun a b => (continuous_apply_apply a b).comp continuous_snd))
  exact (tame_cond (stable_alive h' V) h2).congr fun κ _ => Eventually.of_forall fun x => by
    ext a b; simp only [Matrix.of_apply, Matrix.sub_apply, jInc]

/-- **The increment of the raw Laplacian** converges. -/
theorem tame_lapInc (h : TameSt l C site bit st) (h' : TameSt l C site bit st') (V : Finset ι)
    (hB : ∀ κ ∈ C, ∃ K : ℝ, ∀ᶠ x in l κ, BlkB (site κ x) bit (st κ x) V K) :
    TameOn l C fun κ x => lapM (lapInc (site κ x) bit (st κ x) (st' κ x) V) := by
  classical
  have h1 := tame_schur (h.w.map_continuous continuous_graphLaplacian) h.w h.w V
    fun κ hκ => (hB κ hκ).imp fun K hK => hK.mono fun x hx => ⟨hx.dU, hx.dB⟩
  have h2 : TameOn l C fun κ x => ((Matrix.of (wAt (site κ x) bit (st' κ x)) : Matrix ι ι ℝ) -
      Matrix.of (wAt (site κ x) bit (st κ x))) - (Matrix.of (schur (TrialUpdates.graphLaplacian (wAt (site κ x) bit (st κ x)))
        (wAt (site κ x) bit (st κ x)) (wAt (site κ x) bit (st κ x)) V) : Matrix ι ι ℝ) :=
    ((h'.w.prodMk h.w).prodMk h1).map_continuous
      (g := fun z : (Matrix ι ι ℝ × Matrix ι ι ℝ) × (ι → ι → ℝ) => z.1.1 - z.1.2 - (Matrix.of z.2 : Matrix ι ι ℝ))
      ((continuous_fst.fst.sub continuous_fst.snd).sub
        (continuous_matrix fun a b => (continuous_apply_apply a b).comp continuous_snd))
  have h3 := (tame_cond (stable_alive h' V) h2).map_continuous (g := fun w : Matrix ι ι ℝ => lapM fun a b => w a b)
    (continuous_matrix fun a b => Complex.continuous_ofReal.comp (continuous_graphLaplacian.matrix_elem a b))
  exact h3.congr fun κ _ => Eventually.of_forall fun x => by
    refine congrArg lapM ?_
    funext a b; simp only [Matrix.of_apply, Matrix.sub_apply, lapInc]

/-- The deleted ports of a step in a chart. -/
def delC (site : ∀ κ x, ι → Torus3D (H κ x).L) (bit : ι → Bool) (o : ∀ κ x, Option (Torus3D (H κ x).L → Bool → Bool))
    (κ : ℝ) (x : X) : Option (Finset ι) := (o κ x).map (selC (site κ x) bit)

/-- **Both increments of a step converge** if the deleted set is stable. -/
theorem tame_chart {o : ∀ κ x, Option (Torus3D (H κ x).L → Bool → Bool)} (h : TameSt l C site bit st)
    (h' : TameSt l C site bit st') (ho : StableOn l C (delC site bit o))
    (hB : ∀ κ ∈ C, ∃ K : ℝ, ∀ᶠ x in l κ, ∀ V, delC site bit o κ x = some V → BlkB (site κ x) bit (st κ x) V K) :
    TameOn l C (fun κ x => chartJ (site κ x) bit (st κ x) (st' κ x) (o κ x)) ∧
      TameOn l C fun κ x => chartR (site κ x) bit (st κ x) (st' κ x) (o κ x) := by
  constructor
  · refine (TameOn.bind ho (G := fun V κ x => V.elim (0 : Matrix ι ι ℂ) fun V => jInc (site κ x) bit (st κ x) (st' κ x) V)
      fun V => ?_).congr fun κ _ => Eventually.of_forall fun x => ?_
    · cases V with
      | none => exact TameOn.const 0
      | some V =>
        refine tame_jInc (h.mono fun κ hκ => hκ.1) (h'.mono fun κ hκ => hκ.1) V fun κ hκ => ?_
        obtain ⟨K, hK⟩ := hB κ hκ.1
        exact ⟨K, by filter_upwards [hK, hκ.2] with x h1 h2; exact h1 V h2⟩
    · unfold delC; cases o κ x <;> rfl
  · refine (TameOn.bind ho (G := fun V κ x => V.elim (0 : Matrix ι ι ℂ) fun V => lapM (lapInc (site κ x) bit (st κ x) (st' κ x) V))
      fun V => ?_).congr fun κ _ => Eventually.of_forall fun x => ?_
    · cases V with
      | none => exact TameOn.const 0
      | some V =>
        refine tame_lapInc (h.mono fun κ hκ => hκ.1) (h'.mono fun κ hκ => hκ.1) V fun κ hκ => ?_
        obtain ⟨K, hK⟩ := hB κ hκ.1
        exact ⟨K, by filter_upwards [hK, hκ.2] with x h1 h2; exact h1 V h2⟩
    · unfold delC; cases o κ x <;> rfl

end Step

/-! ## The records of the stored trial -/

section Shape

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} [∀ κ, NeBot (l κ)] {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {s j : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)} {B : Finset Site3D} {c : ∀ κ x, Torus3D (H κ x).L}
  {B₀ : ∀ κ x, Finset (Torus3D (H κ x).L)} {E A : ℝ → X → ℝ} {rec : ∀ κ x, Torus3D (H κ x).L → SiteData}
  {mass : ∀ κ x, Torus3D (H κ x).L → ℝ} {sgn : ∀ κ x, Torus3D (H κ x).L → Bool}
  {ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)}

/-- Site of a port of the shape. -/
def shSite (c : ∀ κ x, Torus3D (H κ x).L) (κ : ℝ) (x : X) (a : ShapePort B) : Torus3D (H κ x).L := c κ x + red (H κ x).L a.1.1

/-- **The records after `n` steps converge** in the chart of the shape: `hst` for the states without the port records, `ho` for the
drawn sites and cascades, `hQ`, `hinj` for the shape, `hB` is the conclusion of `StoredEntry.stepBlk`, `TrialBlk.of_trialBound`. -/
theorem tame_shape (n : ℕ)
    (hst : ∀ i ≤ n, TameSt l C (shSite (B := B) c) (fun a : ShapePort B => a.2)
      fun κ x => siteRun (T κ x) (B₀ κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) (ω κ x) i)
    (ho : ∀ i < n, StableOn l C (delC (shSite (B := B) c) (fun a : ShapePort B => a.2)
      fun κ x => stepDel (T κ x) (ω κ x) (siteRun (T κ x) (B₀ κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) (ω κ x) i)))
    (hQ : ∀ κ ∈ C, ∀ᶠ x in l κ, (T κ x).Q_0 = B.image (fun v => c κ x + red (H κ x).L v) ∧
      Set.InjOn (fun v => c κ x + red (H κ x).L v) (B : Set Site3D))
    {t₀ : ℝ → ℝ} (ht : ∀ κ ∈ C, 0 < t₀ κ ∧ Tendsto (fun x => (T κ x).t) (l κ) (𝓝 (t₀ κ)))
    (hB : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ i < n, ∀ D,
      stepDel (T κ x) (ω κ x) (GapLoc.locRun (T κ x) (B₀ κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) i (ω κ x)) = some D →
      StBlk (T κ x) (T κ x).t⁻¹ (GapLoc.locRun (T κ x) (B₀ κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) i (ω κ x))
        (selP (T κ x) D)) :
    TameOn l C (fun κ x => shapeJ (T κ x) (B₀ κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) (ω κ x) B (c κ x) n) ∧
      TameOn l C fun κ x => shapeR (T κ x) (B₀ κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) (ω κ x) B (c κ x) n := by
  have key : ∀ i < n, ∀ κ ∈ C, ∃ K : ℝ, ∀ᶠ x in l κ, ∀ V, delC (shSite (B := B) c) (fun a : ShapePort B => a.2)
      (fun κ x => stepDel (T κ x) (ω κ x) (siteRun (T κ x) (B₀ κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) (ω κ x) i)) κ x =
        some V → BlkB (shSite c κ x) (fun a : ShapePort B => a.2)
          (siteRun (T κ x) (B₀ κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) (ω κ x) i) V K := by
    intro i hi κ hκ
    obtain ⟨h1, h2⟩ := ht κ hκ
    have h3 : ∀ᶠ x in l κ, max 4 ((T κ x).t⁻¹ ^ 63) < max 4 ((t₀ κ)⁻¹ ^ 63) + 1 :=
      (tendsto_const_nhds.max ((h2.inv₀ h1.ne').pow 63)).eventually_lt_const (lt_add_one _)
    refine ⟨max 4 ((t₀ κ)⁻¹ ^ 63) + 1, ?_⟩
    filter_upwards [h3, hQ κ hκ, hB κ hκ] with x h4 h5 h6 V hV
    obtain ⟨e, e1, e2⟩ := exists_chart (T κ x) h5.1 h5.2
    obtain ⟨g1, -, -⟩ := locRun_chart e e1 e2 (B₀ κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) (ω κ x) i
    unfold delC at hV
    obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 hV
    dsimp only at hD
    rw [← g1] at hD ⊢
    rw [stepDel_forget] at hD
    have h7 := blkB_of_stBlk e e1 e2 (h6 i hi D hD)
    exact ⟨h7.kU, fun a b => (h7.kB a b).trans h4.le, h7.dU, fun a b => (h7.dB a b).trans h4.le⟩
  have h1 := fun i (hi : i < n) => tame_chart (hst i hi.le) (hst (i + 1) hi) (ho i hi) (key i hi)
  have hsum : ∀ F : ℕ → ℝ → X → Matrix (ShapePort B) (ShapePort B) ℂ, (∀ i < n, TameOn l C (F i)) →
      TameOn l C fun κ x => ∑ i ∈ Finset.range n, F i κ x := fun F hF => by
    have h2 : TameOn l C fun κ x (i : Fin n) => F i κ x := TameOn.pi fun i => hF i i.2
    refine (h2.map_continuous (g := fun z : Fin n → Matrix (ShapePort B) (ShapePort B) ℂ => ∑ i, z i)
      (continuous_finsetSum _ fun i _ => continuous_apply i)).congr fun κ _ => Eventually.of_forall fun x => ?_
    exact Fin.sum_univ_eq_sum_range (fun i => F i κ x) n
  exact ⟨hsum _ fun i hi => (h1 i hi).1, hsum _ fun i hi => (h1 i hi).2⟩

end Shape

end

end Anderson3D.PrefixLim
