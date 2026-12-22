import Anderson3D.GapARetryTile
import Anderson3D.GapALegalFormTileSum

/-!
# Part A, form records along a list of tiles

One statement for the finished sweep and for the path "tiles before `j`, then a trial at `j`".

* `BlockRec`: record bound of the steps `b .. e` of a sequence of mass states, near one tile.
* `blockRec_congr`: only the states `b .. e` matter.
* `blocks_energyRecords`: `EnergyRecords` from the bounds of the blocks and the sum of the far parts.
  The overlap is `schedNc`, so the constant does not depend on the number of tiles or on `L`.
* `path_energyRecords`: finished tiles before `j` and one trial at `j` up to the slot `k`.
-/

namespace Anderson3D.OrdinaryTile.GapARetry

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapA.Exec
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.GapAL Anderson3D.GapAJoin
open Anderson3D.GapA.Sched
open Anderson3D.OrdinaryTile.GapAPre Anderson3D.OrdinaryTile.GapAPass
open AndersonTools

noncomputable section

section Block

variable {P : ScaleParams} {H : HorizonConfig P} {A₀ : Finset (Torus3D H.L)}

/-- **Record bound of the steps `b .. e`**: `ε` times the split energy on the ports `Q` and the
gradient region `R`, plus the far part `F`. -/
def BlockRec (P : ScaleParams) {H : HorizonConfig P} (A₀ : Finset (Torus3D H.L)) (B : ℝ)
    (Ms : ℕ → MassState H.L) (b e : ℕ) (Q : Finset ({i // i ∈ A₀} ⊕ {i // i ∈ A₀}))
    (R : Finset (Torus3D H.L)) (ε : ℝ)
    (F : ({i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) → (Torus3D H.L → ℂ) → ℝ) : Prop :=
  ∀ f v, |∑ k ∈ Finset.Ico b e, globRec P A₀ (Ms k) (Ms (k + 1)) f| ≤
    ε * splitE portSiteOf B Q R f v + F f v

variable {B : ℝ} {Ms Ms' : ℕ → MassState H.L} {b e : ℕ}
  {Q : Finset ({i // i ∈ A₀} ⊕ {i // i ∈ A₀})} {R : Finset (Torus3D H.L)} {ε ε' : ℝ}
  {F : ({i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) → (Torus3D H.L → ℂ) → ℝ}

/-- A step record of `portEnergy` depends on the two states of the step only. -/
lemma stepRec_globRec (n k : ℕ) (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) :
    (portEnergy A₀ P.w P.q n Ms).stepRec k f = globRec P A₀ (Ms k) (Ms (k + 1)) f := rfl

lemma blockRec_congr (h : BlockRec P A₀ B Ms b e Q R ε F) (hM : ∀ k, b ≤ k → k ≤ e → Ms' k = Ms k) :
    BlockRec P A₀ B Ms' b e Q R ε F := fun f v => by
  rw [Finset.sum_congr rfl fun k hk => ?_]
  · exact h f v
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
    rw [hM k h1 h2.le, hM (k + 1) (h1.trans (Nat.le_succ k)) h2]

/-- A block of a sequence read from `b` on. -/
lemma blockRec_shift {m : ℕ} (h : BlockRec P A₀ B Ms 0 m Q R ε F) (hM : ∀ k ≤ m, Ms' (b + k) = Ms k) :
    BlockRec P A₀ B Ms' b (b + m) Q R ε F := fun f v => by
  have h1 := h f v
  rw [Finset.sum_Ico_eq_sum_range, Nat.sub_zero] at h1
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl fun k hk => ?_]
  · exact h1
  · have hk' := Finset.mem_range.1 hk
    rw [hM k hk'.le, add_assoc, hM (k + 1) hk', Nat.zero_add]

lemma blockRec_mono (hB : 0 ≤ B) (h : BlockRec P A₀ B Ms b e Q R ε F) (hε : ε ≤ ε') :
    BlockRec P A₀ B Ms b e Q R ε' F := fun f v =>
  (h f v).trans (by
    have := mul_le_mul_of_nonneg_right hε (splitE_nonneg portSiteOf hB Q R f v)
    linarith)

end Block

section Sum

variable {P : ScaleParams} {H : HorizonConfig P} (I : SchedInp P H) (s : Fin H.m)

/-- An overlap bound over all tiles bounds the overlap along a list without repetitions. -/
lemma card_range_le {n N M : ℕ} {e : ℕ → Fin n} (he : Set.InjOn e (Finset.range N : Set ℕ))
    (p : Fin n → Prop) [DecidablePred p] (h : (Finset.univ.filter p).card ≤ M) :
    ((Finset.range N).filter fun a => p (e a)).card ≤ M := by
  refine le_trans ?_ h
  refine Finset.card_le_card_of_injOn e (fun a ha => ?_) (he.mono fun a ha => ?_)
  · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ha).2⟩)
  · exact Finset.mem_coe.2 (Finset.mem_filter.1 ha).1

/-- Constant of the form records of a list of tiles. -/
def recC (P : ScaleParams) (C₀ C₁ Chi₀ m₀ : ℝ) : ℝ :=
  (schedNc * C₀ + C₁) * (4 * Chi₀ + 2 / (P.w * m₀))

/-- **Form records of a list of tiles.** Block `a` belongs to the tile `e a` with the configuration of
the first trial or of the retry (`aux a`); the last block may be a part of a trial. -/
theorem blocks_energyRecords (ht : H.clock s.val ≤ schedTstar I.B) {st_in : GlobalStageState H.L}
    (h0 : st_in.t0 = H.clock 0) (h1 : st_in.t = H.clock s.val) {n N : ℕ} {Ms : ℕ → MassState H.L}
    {bd : ℕ → ℕ} (hz : bd 0 = 0) (hm : Monotone bd) (hl : bd N = n)
    {e : ℕ → Fin (I.grid s).nT} (he : Set.InjOn e (Finset.range N : Set ℕ)) (aux : ℕ → Bool)
    {Chi Chi₀ m₀ C₀ C₁ δ : ℝ} (hC0 : 0 ≤ C₀) (hC : 0 ≤ Chi) (hCC : Chi ≤ Chi₀)
    (hm₀ : 0 < m₀) (hδ : 0 ≤ δ) (hδ1 : δ ≤ C₁ * formClk (H.clock s.val))
    {Fa : ℕ → ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet} → ℂ) →
      (Torus3D H.L → ℂ) → ℝ}
    (hblk : ∀ a < N, BlockRec P st_in.activeSet (H.clock 0 * H.clock s.val) Ms (bd a) (bd (a + 1))
      (boxQ st_in.activeSet (I.cfg s (e a) (aux a))) (boxRa I s (e a))
      (C₀ * formClk (H.clock s.val)) (Fa a))
    (hfar : ∀ f v, ∑ a ∈ Finset.range N, Fa a f v ≤
      δ * splitE portSiteOf (H.clock 0 * H.clock s.val) Finset.univ Finset.univ f v) :
    EnergyRecords P st_in n Ms Chi m₀ (recC P C₀ C₁ Chi₀ m₀ * formClk (H.clock s.val)) := by
  classical
  have hF : 0 ≤ formClk (H.clock s.val) := (Real.rpow_pos_of_pos (H.clock_pos _) _).le
  have hw := P.hw_pos
  refine ⟨N, schedNc, bd, fun a => boxQ st_in.activeSet (I.cfg s (e a) (aux a)),
    fun a => boxRa I s (e a), Fa, δ, C₀ * formClk (H.clock s.val), mul_nonneg hC0 hF, hδ,
    ⟨hz, hm, hl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro f v; rw [h0, h1]; exact hfar f v
  · intro a ha f v; rw [h0, h1]; exact hblk a ha f v
  · intro p
    have h2 := card_range_le he (fun k => portSiteOf p ∈ (I.cfg s k false).Q_0)
      (I.nbhd_overlap ht le_rfl (portSiteOf p))
    refine le_trans (Finset.card_le_card fun a ha => ?_) h2
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 ha
    exact Finset.mem_filter.2 ⟨h3, (Finset.mem_filter.1 h4).2⟩
  · intro x
    exact card_range_le he (fun k => x ∈ boxRa I s k) (boxRa_overlap I s ht x)
  · have h2 : 0 ≤ 2 / (P.w * m₀) := by positivity
    have h3 : (0 : ℝ) ≤ schedNc := Nat.cast_nonneg _
    have h4 : 0 ≤ schedNc * (C₀ * formClk (H.clock s.val)) + δ := by positivity
    calc _ ≤ (schedNc * (C₀ * formClk (H.clock s.val)) + C₁ * formClk (H.clock s.val)) *
          (4 * Chi₀ + 2 / (P.w * m₀)) := by
            refine mul_le_mul (by linarith) (by linarith) (by positivity) ?_
            linarith
      _ = _ := by unfold recC; ring

/-! ### The path to a prefix of the trial at `j` -/

/-- Boundaries of the path: the tiles before `j`, then `m` steps. -/
def pathBd (bd : ℕ → ℕ) (j m a : ℕ) : ℕ := if a ≤ j then bd a else bd j + m

lemma pathBd_mono {bd : ℕ → ℕ} (hm : Monotone bd) (j m : ℕ) : Monotone (pathBd bd j m) := by
  intro a b h
  unfold pathBd
  split_ifs with h1 h2 h2
  · exact hm h
  · exact (hm h1).trans (Nat.le_add_right _ _)
  · omega
  · exact le_rfl

section Path

variable {l : ℕ} {T : TileConfig P H s.val l} {st1 : GlobalStageState H.L} {mass1 : Torus3D H.L → ℝ}
  {σ₁ : Torus3D H.L → Bool} {A_pass : ℝ} {ωT : TileOmega P H T} {n₀ : ℕ} {M : ℕ → MassState H.L}

lemma trialPath_lo {m : ℕ} (h : m ≤ n₀) : trialPath T st1 mass1 σ₁ A_pass n₀ M ωT m = M m := by
  unfold trialPath joinPath; exact ite_eq_left h

lemma trialPath_hi (m : ℕ) : trialPath T st1 mass1 σ₁ A_pass n₀ M ωT (n₀ + m) =
    trialSeq T st1 mass1 σ₁ A_pass ωT (M n₀) m := by
  unfold trialPath joinPath
  split_ifs with h
  · obtain rfl : m = 0 := by omega
    rfl
  · rw [Nat.add_sub_cancel_left]

/-- **Form records along the path "tiles before `j`, then a trial at `j` up to the slot `k`".** The
finished tiles are read from `M`, the trial from its own sequence. -/
theorem path_energyRecords (ht : H.clock s.val ≤ schedTstar I.B) {st_in : GlobalStageState H.L}
    (h0 : st_in.t0 = H.clock 0) (h1 : st_in.t = H.clock s.val) {bd : ℕ → ℕ} (hz : bd 0 = 0)
    (hm : Monotone bd) {j : ℕ} {e : ℕ → Fin (I.grid s).nT}
    (he : Set.InjOn e (Finset.range (j + 1) : Set ℕ)) (aux : ℕ → Bool)
    {Chi Chi₀ m₀ C₀ C₁ δ : ℝ} (hC0 : 0 ≤ C₀) (hC : 0 ≤ Chi) (hCC : Chi ≤ Chi₀)
    (hm₀ : 0 < m₀) (hδ : 0 ≤ δ) (hδ1 : δ ≤ C₁ * formClk (H.clock s.val))
    {Fa : ℕ → ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet} → ℂ) →
      (Torus3D H.L → ℂ) → ℝ}
    (hfin : ∀ a < j, BlockRec P st_in.activeSet (H.clock 0 * H.clock s.val) M (bd a) (bd (a + 1))
      (boxQ st_in.activeSet (I.cfg s (e a) (aux a))) (boxRa I s (e a))
      (C₀ * formClk (H.clock s.val)) (Fa a))
    (k : ℕ)
    (hlast : BlockRec P st_in.activeSet (H.clock 0 * H.clock s.val)
      (trialSeq T st1 mass1 σ₁ A_pass ωT (M (bd j))) 0 (k + 1)
      (boxQ st_in.activeSet (I.cfg s (e j) (aux j))) (boxRa I s (e j))
      (C₀ * formClk (H.clock s.val)) (Fa j))
    (hfar : ∀ f v, ∑ a ∈ Finset.range (j + 1), Fa a f v ≤
      δ * splitE portSiteOf (H.clock 0 * H.clock s.val) Finset.univ Finset.univ f v) :
    EnergyRecords P st_in (bd j + (k + 1)) (trialPath T st1 mass1 σ₁ A_pass (bd j) M ωT) Chi m₀
      (recC P C₀ C₁ Chi₀ m₀ * formClk (H.clock s.val)) := by
  have e1 : ∀ a ≤ j, pathBd bd j (k + 1) a = bd a := fun a ha => ite_eq_left ha
  have e2 : pathBd bd j (k + 1) (j + 1) = bd j + (k + 1) := ite_eq_right (by omega)
  refine blocks_energyRecords I s ht h0 h1 (bd := pathBd bd j (k + 1)) ((e1 0 (Nat.zero_le _)).trans hz)
    (pathBd_mono hm _ _) e2 he aux hC0 hC hCC hm₀ hδ hδ1 (fun a ha => ?_) hfar
  rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | rfl
  · rw [e1 a h.le, e1 (a + 1) h]
    exact blockRec_congr (hfin a h) fun m _ h2 => trialPath_lo s (h2.trans (hm h))
  · rw [e1 a le_rfl, e2]
    exact blockRec_shift hlast fun m _ => trialPath_hi s m

end Path

end Sum

end

end Anderson3D.OrdinaryTile.GapARetry
