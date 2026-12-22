import Anderson3D.PrefixLimBox
import Anderson3D.AugRunStoredBlk

/-!
# The running inverse of a tile trial converges

* `tame_cutExt` : the box inverse extended by zero, in a chart `f` of a set which contains the box. The box may change with the
  horizon, only the shape in the chart has to be stable. No bound on the inverse enters.
* `tame_entryG` : the entering inverse of a stored trial converges in a chart.
* `wood_chart` : the update formula `woodburyUpdateRes` in a chart is `wood`.
* `locRun_fullG` : along a stored trial whose tests hold, the running inverse is one update of the entering one.
* `tame_fullG` : hence it converges in a chart, if the entering inverse, the edited set and the cumulative shift do. The limit of the
  divisor is invertible because of the divisor test `X ^ 100`.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.ResetGeom Anderson3D.PrefixTree Anderson3D.GapLoc
open Anderson3D.GapTrans Anderson3D.GapCRow Anderson3D.AugSweep
open AndersonTools

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

section Ext

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} [∀ κ, NeBot (l κ)] {L : ℝ → X → ℕ} [∀ κ x, NeZero (L κ x)]
  {Q : ∀ κ x, Finset (Torus3D (L κ x))} {y : ∀ κ x, Torus3D (L κ x) → ℂ} {f : ∀ κ x, n → Torus3D (L κ x)}

/-- **The box inverse extended by zero converges.** -/
theorem tame_cutExt (hf : ∀ κ ∈ C, ∀ᶠ x in l κ, Function.Injective (f κ x) ∧ ∀ z ∈ Q κ x, ∃ i, f κ x i = z)
    (hQ : StableOn l C fun κ x (i : n) => decide (f κ x i ∈ Q κ x))
    (hadj : StableOn l C fun κ x (i j : n) => decide (torusAdj (L κ x) (f κ x i) (f κ x j)))
    (hy : ∀ i, TameOn l C fun κ x => y κ x (f κ x i)) {E : ℝ → X → ℝ} (hE : TameOn l C E)
    (hbox : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, ∀ (S : Finset n) (e : {i // i ∈ S} ≃ {z // z ∈ Q κ x}),
      IsBox c ((cutSchrodingerMat (L κ x) (Q κ x) (y κ x) 0).submatrix e e)) :
    TameOn l C fun κ x => ((cutExt (Q κ x) (y κ x) (E κ x)).submatrix (f κ x) (f κ x) : Matrix n n ℂ) := by
  refine TameOn.bind hQ (G := fun _ κ x => (cutExt (Q κ x) (y κ x) (E κ x)).submatrix (f κ x) (f κ x)) fun m => ?_
  obtain ⟨S, hS⟩ : ∃ S : Finset n, S = Finset.univ.filter fun i => m i = true := ⟨_, rfl⟩
  let M : ℝ → X → Matrix {i // i ∈ S} {i // i ∈ S} ℂ := fun κ x => Matrix.of fun i j =>
    (if i = j then y κ x (f κ x i.1) else 0) - if torusAdj (L κ x) (f κ x i.1) (f κ x j.1) then 1 else 0
  have hC : {κ ∈ C | ∀ᶠ x in l κ, (fun i => decide (f κ x i ∈ Q κ x)) = m} ⊆ C := fun κ hκ => hκ.1
  have hM : TameOn l {κ ∈ C | ∀ᶠ x in l κ, (fun i => decide (f κ x i ∈ Q κ x)) = m} M := by
    refine (((hadj.mono hC).tame.prodMk (TameOn.pi fun i => (hy i).mono hC)).map_continuous
      (g := fun p : (n → n → Bool) × (n → ℂ) => (Matrix.of fun i j => (if i = j then p.2 i.1 else 0) -
        if p.1 i.1 j.1 then 1 else 0 : Matrix {i // i ∈ S} {i // i ∈ S} ℂ)) ?_).congr
        fun κ _ => Eventually.of_forall fun x => ?_
    · refine continuous_matrix fun i j => ?_
      simp only [Matrix.of_apply]
      refine Continuous.sub ?_ ?_
      · split_ifs
        · exact (continuous_apply i.1).comp continuous_snd
        · exact continuous_const
      · exact (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℂ) else 0)).comp
          ((continuous_apply_apply i.1 j.1).comp continuous_fst)
    · ext i j; simp [M]
  -- eventually the box has a chart by `S`
  have hch : ∀ κ ∈ {κ ∈ C | ∀ᶠ x in l κ, (fun i => decide (f κ x i ∈ Q κ x)) = m}, ∀ᶠ x in l κ,
      ∃ e : {i // i ∈ S} ≃ {z // z ∈ Q κ x}, (∀ i, (e i).1 = f κ x i.1) ∧ ∀ i, i ∈ S ↔ f κ x i ∈ Q κ x := fun κ hκ => by
    filter_upwards [hf κ hκ.1, hκ.2] with x h1 h2
    have h3 : ∀ i, i ∈ S ↔ f κ x i ∈ Q κ x := fun i => by
      rw [hS, Finset.mem_filter, ← h2]; simp
    refine ⟨Equiv.ofBijective (fun i => ⟨f κ x i.1, (h3 i.1).1 i.2⟩) ⟨fun i j h => ?_, fun z => ?_⟩, fun i => rfl, h3⟩
    · exact Subtype.ext (h1.1 (congrArg Subtype.val h))
    · obtain ⟨i, hi⟩ := h1.2 z.1 z.2
      exact ⟨⟨i, (h3 i).2 (hi ▸ z.2)⟩, Subtype.ext hi⟩
  have hMe : ∀ κ x (e : {i // i ∈ S} ≃ {z // z ∈ Q κ x}), (∀ i, (e i).1 = f κ x i.1) →
      M κ x = (cutSchrodingerMat (L κ x) (Q κ x) (y κ x) 0).submatrix e e := fun κ x e h => by
    ext i j; rw [chart_apply, h, h]; rfl
  have hinv := tame_box_inv hM (fun κ hκ => by
    obtain ⟨c, hc, h1⟩ := hbox κ hκ.1
    refine ⟨c, hc, ?_⟩
    filter_upwards [h1, hch κ hκ] with x h2 ⟨e, h3, _⟩
    rw [hMe κ x e h3]; exact h2 S e) (hE.mono hC)
  refine (hinv.map_continuous (g := fun N : Matrix {i // i ∈ S} {i // i ∈ S} ℂ =>
    (Matrix.of fun i j => if h : i ∈ S ∧ j ∈ S then N ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 : Matrix n n ℂ)) ?_).congr fun κ hκ => ?_
  · refine continuous_matrix fun i j => ?_
    simp only [Matrix.of_apply]
    split_ifs with h
    · exact continuous_id.matrix_elem _ _
    · exact continuous_const
  · filter_upwards [hch κ hκ] with x ⟨e, h3, h4⟩
    ext i j
    rw [Matrix.of_apply, Matrix.submatrix_apply]
    by_cases h : i ∈ S ∧ j ∈ S
    · rw [dite_eq_left h, hMe κ x e h3, ← cut_energy, ← cutExt_chart, h3, h3]
    · rw [dite_eq_right h]
      unfold cutExt
      rw [dite_eq_right fun h' => h ⟨(h4 i).2 h'.1, (h4 j).2 h'.2⟩]

end Ext

/-! ## The update -/

section Wood

variable {L : ℕ} [NeZero L] {f : n → Torus3D L}

/-- The chart of a set of sites. -/
def pull (f : n → Torus3D L) (Z : Finset (Torus3D L)) : Finset n := Finset.univ.filter fun i => f i ∈ Z

/-- The chart of a set in the range. -/
def pullEquiv (hf : Function.Injective f) {Z : Finset (Torus3D L)} (hZ : ∀ z ∈ Z, ∃ i, f i = z) :
    {i // i ∈ pull f Z} ≃ {z // z ∈ Z} :=
  Equiv.ofBijective (fun i => ⟨f i.1, (Finset.mem_filter.1 i.2).2⟩)
    ⟨fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)), fun z => by
      obtain ⟨i, hi⟩ := hZ z.1 z.2
      exact ⟨⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi ▸ z.2⟩⟩, Subtype.ext hi⟩⟩

omit [NeZero L] in
lemma divZ_chart (hf : Function.Injective f) {Z : Finset (Torus3D L)} (hZ : ∀ z ∈ Z, ∃ i, f i = z)
    (G : Matrix (Torus3D L) (Torus3D L) ℂ) (d : Torus3D L → ℂ) :
    divZ (G.submatrix f f) (pull f Z) (fun i => d (f i)) = (1 + G.submatrix (Subtype.val : {z // z ∈ Z} → _) Subtype.val *
      Matrix.diagonal fun z : {z // z ∈ Z} => d z.1).submatrix (pullEquiv hf hZ) (pullEquiv hf hZ) := by
  ext i j
  simp only [divZ, Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.one_apply,
    (pullEquiv hf hZ).injective.eq_iff]
  rfl

/-- **The update in a chart.** -/
theorem wood_chart (hf : Function.Injective f) {Z : Finset (Torus3D L)} (hZ : ∀ z ∈ Z, ∃ i, f i = z)
    (G : Matrix (Torus3D L) (Torus3D L) ℂ) (d : Torus3D L → ℂ) :
    (woodburyUpdateRes G Z d).submatrix f f = wood (G.submatrix f f) (pull f Z) fun i => d (f i) := by
  ext i j
  have h1 : (woodburyUpdateRes G Z d).submatrix f f i j = G (f i) (f j) - ∑ a : {z // z ∈ Z}, ∑ b : {z // z ∈ Z},
      G (f i) a.1 * (Matrix.diagonal (fun z : {z // z ∈ Z} => d z.1) *
        (1 + G.submatrix (Subtype.val : {z // z ∈ Z} → _) Subtype.val * Matrix.diagonal fun z : {z // z ∈ Z} => d z.1)⁻¹ :
          Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ) a b *
          G b.1 (f j) := rfl
  rw [h1, wood, divZ_chart hf hZ, Matrix.inv_submatrix_equiv]
  refine congrArg₂ (· - ·) rfl ?_
  rw [← Equiv.sum_comp (pullEquiv hf hZ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (pullEquiv hf hZ)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul]
  rfl

end Wood

section Run

variable {P : ScaleParams} {H : HorizonConfig P} {s j : ℕ} {T : TileConfig P H s j} {X A cT cS cP Er : ℝ}
  {B : Finset (Torus3D H.L)} {rec : Torus3D H.L → SiteData} {m' : Torus3D H.L → ℝ} {σ' : Torus3D H.L → Bool}

/-- **The running inverse is one update of the entering inverse**, as long as the tests hold. -/
theorem locRun_fullG (I : StoredEntry T X A B Er rec m' σ') (h1 : cT ≤ 16 / 15) (h2 : cS ≤ 8 / 15) (h3 : cP ≤ 8 / 15)
    (ω : TileOmega P H T) {k : ℕ} (hk : k ≤ T.numSlots)
    (hp : PassTo T X A cT cS cP (locInit T B Er rec m' σ') (fun k => locRun T B Er rec m' σ' A k ω) k) :
    (locRun T B Er rec m' σ' A k ω).fullG = woodburyUpdateRes (locInit T B Er rec m' σ').fullG
      (locRun T B Er rec m' σ' A k ω).editedSet (locRun T B Er rec m' σ' A k ω).cumDiagShift := by
  obtain ⟨η, C1, u0, ρ, N, K, st, m, σ, I1, I2⟩ := I
  obtain ⟨δ, R, E, hB, -⟩ := I1.core I2 ω
  obtain ⟨a1, -, a3, -⟩ := exact_of_pass E I2.gap ω hB h1 h2 h3 hk hp
  exact (full_eq E.D ω hk a1 fun i hi => ⟨(a3 i hi).1, (hp.div i hi).1⟩).2

end Run

section Family

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} [∀ κ, NeBot (l κ)] {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {s j : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)}
  {B : ∀ κ x, Finset (Torus3D (H κ x).L)} {E A : ℝ → X → ℝ} {rec : ∀ κ x, Torus3D (H κ x).L → SiteData}
  {mass : ∀ κ x, Torus3D (H κ x).L → ℝ} {sgn : ∀ κ x, Torus3D (H κ x).L → Bool}
  {ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)} {f : ∀ κ x, n → Torus3D (H κ x).L} {cT cS cP : ℝ → X → ℝ}

omit [DecidableEq n] in
/-- **The running inverse of the stored trial converges** in a chart `f` which contains the edited sites. -/
theorem tame_fullG [DecidableEq n] (k : ℕ)
    (hf : ∀ κ ∈ C, ∀ᶠ x in l κ, Function.Injective (f κ x) ∧
      ∀ z ∈ (locRun (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) k (ω κ x)).editedSet, ∃ i, f κ x i = z)
    {t₀ : ℝ → ℝ} (ht : ∀ κ ∈ C, 0 < t₀ κ ∧ Tendsto (fun x => (T κ x).t) (l κ) (𝓝 (t₀ κ)))
    (hI : ∀ κ ∈ C, ∀ᶠ x in l κ, StoredEntry (T κ x) (T κ x).t⁻¹ (A κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) ∧
      cT κ x ≤ 16 / 15 ∧ cS κ x ≤ 8 / 15 ∧ cP κ x ≤ 8 / 15 ∧ k ≤ (T κ x).numSlots ∧
      PassTo (T κ x) (T κ x).t⁻¹ (A κ x) (cT κ x) (cS κ x) (cP κ x) (locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x))
        (fun k => locRun (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) k (ω κ x)) k)
    (hG : TameOn l C fun κ x => ((locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)).fullG.submatrix
      (f κ x) (f κ x) : Matrix n n ℂ))
    (hZ : StableOn l C fun κ x =>
      pull (f κ x) (locRun (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) k (ω κ x)).editedSet)
    (hd : TameOn l C fun κ x (i : n) =>
      (locRun (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) k (ω κ x)).cumDiagShift (f κ x i)) :
    TameOn l C fun κ x => ((locRun (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) k (ω κ x)).fullG.submatrix
      (f κ x) (f κ x) : Matrix n n ℂ) := by
  refine (TameOn.bind hZ (G := fun Z κ x => wood ((locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)).fullG.submatrix
      (f κ x) (f κ x)) Z fun i => (locRun (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x) (A κ x) k (ω κ x)).cumDiagShift
        (f κ x i)) fun Z => ?_).congr fun κ hκ => ?_
  · refine tame_wood (hG.mono fun κ hκ => hκ.1) (hd.mono fun κ hκ => hκ.1) Z fun κ hκ => ?_
    obtain ⟨h1, h2⟩ := ht κ hκ.1
    have h3 : ∀ᶠ x in l κ, (T κ x).t⁻¹ ^ 100 < (t₀ κ)⁻¹ ^ 100 + 1 :=
      ((h2.inv₀ h1.ne').pow 100).eventually_lt_const (lt_add_one _)
    refine ⟨(t₀ κ)⁻¹ ^ 100 + 1, ?_⟩
    filter_upwards [h3, hf κ hκ.1, hI κ hκ.1, hκ.2] with x h4 h5 h6 h7
    obtain ⟨-, -, -, -, -, h8⟩ := h6
    obtain ⟨u, b⟩ := h8.div k le_rfl
    rw [← h7, divZ_chart h5.1 h5.2]
    refine ⟨by rw [Matrix.det_submatrix_equiv_self]; exact u, fun a a' => ?_⟩
    rw [Matrix.inv_submatrix_equiv, Matrix.submatrix_apply]
    exact (HeatScores.norm_entry_le_of_opNormLe b _ _).trans h4.le
  · filter_upwards [hf κ hκ, hI κ hκ] with x h5 h6
    obtain ⟨h0, h1, h2, h3, hk, h8⟩ := h6
    rw [locRun_fullG h0 h1 h2 h3 (ω κ x) hk h8, wood_chart h5.1 h5.2]

/-- **The entering inverse of the stored trial converges** in a chart `f` which contains the trimmed box. The invertibility of the
limit comes from the damping `q t (c_r / 2)` of the box operator, which has to keep a positive limit. -/
theorem tame_entryG (hI : ∀ κ ∈ C, ∀ᶠ x in l κ,
      StoredEntry (T κ x) (T κ x).t⁻¹ (A κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x))
    (hc : ∀ κ ∈ C, ∃ c₀ > 0, Tendsto (fun x => (P κ x).q * (T κ x).t * ((P κ x).c_r / 2)) (l κ) (𝓝 c₀))
    (hf : ∀ κ ∈ C, ∀ᶠ x in l κ, Function.Injective (f κ x) ∧
      ∀ z ∈ trimBox (B κ x) (locInit (T κ x) (B κ x) 0 (rec κ x) (mass κ x) (sgn κ x)).curSt, ∃ i, f κ x i = z)
    (hQ : StableOn l C fun κ x (i : n) =>
      decide (f κ x i ∈ trimBox (B κ x) (locInit (T κ x) (B κ x) 0 (rec κ x) (mass κ x) (sgn κ x)).curSt))
    (hadj : StableOn l C fun κ x (i j : n) => decide (torusAdj (H κ x).L (f κ x i) (f κ x j)))
    (hy : ∀ i, TameOn l C fun κ x => trialDiag (T κ x) (B κ x) (rec κ x) (mass κ x) (sgn κ x) (f κ x i)) (hE : TameOn l C E) :
    TameOn l C fun κ x => ((locInit (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)).fullG.submatrix
      (f κ x) (f κ x) : Matrix n n ℂ) := by
  refine (tame_cutExt hf hQ hadj hy hE fun κ hκ => ?_).congr fun κ hκ => (hI κ hκ).mono fun x h => ?_
  · obtain ⟨c₀, h0, h1⟩ := hc κ hκ
    refine ⟨c₀ / 2, half_pos h0, ?_⟩
    filter_upwards [hI κ hκ, h1.eventually_const_lt (half_lt_self h0)] with x h2 h3 S e
    obtain ⟨η, C1, u0, ρ, N, K, st, m, σ, I1, I2⟩ := h2
    exact (isBox_tile I1 I2 e 0).mono h3.le
  · obtain ⟨η, C1, u0, ρ, N, K, st, m, σ, I1, I2⟩ := h
    have hL : 3 ≤ (H κ x).L := by have := I2.L_big; omega
    exact congrArg (fun M : Matrix _ _ ℂ => M.submatrix (f κ x) (f κ x))
      (locInit_fullG hL (T κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x)).symm

end Family

end

end Anderson3D.PrefixLim
