import Anderson3D.PrefixResetForm

/-!
# The resolvent cuts in `[-8, 8]` are eventually constant

* `stableOn_entOsc` : the test of the greedy cuts on one cell. No tie occurs off countably many factors `κ`.
* `mesh_eventually` : the mesh is fine enough at one fixed depth, by the limit matrix. So the depth is eventually constant.
* `cutsOn_matCuts` : **the cuts of `matCuts` in `[-8, 8]` are eventually constant.** The matrix converges and is a box operator with
  damping bounded below; the block, the number `K` are eventually constant; `δ` converges and is bounded below.
* `cutsOn_boxCuts` : the same for `boxCuts`, in a chart of a set which contains the box.

The old cuts outside `[-8, 8]` contain no factor, and nothing is claimed for them.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Matrix
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.GapCRow Anderson3D.GapLoc Anderson3D.PrefixTree Anderson3D.GreedyCuts Anderson3D.PrefixRule

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## 1. The test of one cell -/

/-- The test of the greedy cuts is the test on the oscillations of the entries. -/
lemma entOsc_iff {M : Matrix n n ℂ} (hinv : ∀ E : ℝ, IsUnit (M - (E : ℂ) • 1).det) (S : Finset n) (ε : ℝ) {a b : ℝ} (hab : a ≤ b) :
    EntOsc M S ε a b ↔ ∀ p : {i // i ∈ S} × {i // i ∈ S},
      oscOn a b (fun E => ((M - (E : ℂ) • 1)⁻¹ p.1.1 p.2.1).re) ≤ ε ∧ oscOn a b (fun E => ((M - (E : ℂ) • 1)⁻¹ p.1.1 p.2.1).im) ≤ ε := by
  have hb : ∀ i j, ∃ K : ℝ, ∀ E ∈ Icc a b, ‖(M - (E : ℂ) • 1)⁻¹ i j‖ ≤ K := fun i j =>
    isCompact_Icc.exists_bound_of_continuousOn (entry_continuous hinv i j).continuousOn
  have h1 : ∀ i j, oscOn a b (fun E => ((M - (E : ℂ) • 1)⁻¹ i j).re) ≤ ε ↔ ∀ E ∈ Icc a b, ∀ e ∈ Icc a b,
      |((M - (E : ℂ) • 1)⁻¹ i j).re - ((M - (e : ℂ) • 1)⁻¹ i j).re| ≤ ε := fun i j =>
    let ⟨_, hK⟩ := hb i j
    oscOn_le_iff hab fun E hE => (Complex.abs_re_le_norm _).trans (hK E hE)
  have h2 : ∀ i j, oscOn a b (fun E => ((M - (E : ℂ) • 1)⁻¹ i j).im) ≤ ε ↔ ∀ E ∈ Icc a b, ∀ e ∈ Icc a b,
      |((M - (E : ℂ) • 1)⁻¹ i j).im - ((M - (e : ℂ) • 1)⁻¹ i j).im| ≤ ε := fun i j =>
    let ⟨_, hK⟩ := hb i j
    oscOn_le_iff hab fun E hE => (Complex.abs_im_le_norm _).trans (hK E hE)
  constructor
  · intro h p
    exact ⟨(h1 _ _).2 fun E hE e he => (h E hE e he _ p.1.2 _ p.2.2).1, (h2 _ _).2 fun E hE e he => (h E hE e he _ p.1.2 _ p.2.2).2⟩
  · intro h E hE e he i hi j hj
    have h3 := h (⟨i, hi⟩, ⟨j, hj⟩)
    exact ⟨(h1 i j).1 h3.1 E hE e he, (h2 i j).1 h3.2 E hE e he⟩

omit [Fintype n] in
lemma entOsc_empty [Fintype n] (M : Matrix n n ℂ) (S : Finset n) (ε : ℝ) {a b : ℝ} (hab : b < a) : EntOsc M S ε a b := fun _ hE =>
  absurd (hE.1.trans hE.2) (not_le.2 hab)

/-- The oscillation of an entry is continuous at an operator which is invertible at every real energy. -/
lemma continuousAt_osc {M₀ : Matrix n n ℂ} (hU : ∀ E : ℝ, IsUnit (M₀ - (E : ℂ) • 1).det) {a b : ℝ} (hab : a ≤ b) (i j : n)
    {g : ℂ → ℝ} (hg : Continuous g) : ContinuousAt (fun M : Matrix n n ℂ => oscOn a b fun E => g ((M - (E : ℂ) • 1)⁻¹ i j)) M₀ := by
  refine continuousAt_oscOn (F := fun (M : Matrix n n ℂ) (E : ℝ) => g ((M - (E : ℂ) • 1)⁻¹ i j)) hab fun E _ => ?_
  have h1 : ContinuousAt (fun p : Matrix n n ℂ × ℝ => p.1 - (p.2 : ℂ) • (1 : Matrix n n ℂ)) (M₀, E) :=
    (continuous_fst.sub ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const)).continuousAt
  have h2 := Tendsto.comp (g := fun M : Matrix n n ℂ => M⁻¹) (continuousAt_matrix_inv (hU E)) h1
  exact (hg.tendsto _).comp (((continuous_apply_apply i j).tendsto _).comp h2)

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} [∀ κ, NeBot (l κ)] {M : ℝ → X → Matrix n n ℂ} {kf : ℝ → X → Factor}
  {δ : ℝ → X → ℝ}

open Classical in
/-- **The test of one cell is eventually constant.** -/
theorem stableOn_entOsc (hM : TameOn l C M) (hbox : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, IsBox c (M κ x))
    (hkf : ∀ κ ∈ C, ∀ᶠ x in l κ, (kf κ x).val = κ) (hδ : TameOn l C δ) (hδ0 : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, c ≤ δ κ x)
    (S : Finset n) (a b : ℝ) : StableOn l C fun κ x => decide (EntOsc (M κ x) S ((kf κ x).val * δ κ x) a b) := by
  rcases lt_or_ge b a with hab | hab
  · exact (stableOn_const true).congr fun κ _ => Eventually.of_forall fun x => (decide_eq_true (entOsc_empty _ _ _ hab)).symm
  have hu := box_lim_isUnit hbox
  have h0 : ∀ (F : ℝ → X → ℝ), ∀ κ ∈ C, ¬ (Tendsto (F κ) (l κ) (𝓝 0) ∧ Tendsto (δ κ) (l κ) (𝓝 0)) := fun F κ hκ h => by
    obtain ⟨c, hc, h1⟩ := hδ0 κ hκ
    exact absurd (ge_of_tendsto h.2 h1) (not_le.2 hc)
  have h1 : ∀ p : {i // i ∈ S} × {i // i ∈ S},
      StableOn l C fun κ x => decide (oscOn a b (fun E => ((M κ x - (E : ℂ) • 1)⁻¹ p.1.1 p.2.1).re) ≤ κ * δ κ x) := fun p =>
    stableOn_le (hM.map (g := fun M : Matrix n n ℂ => oscOn a b fun E => ((M - (E : ℂ) • 1)⁻¹ p.1.1 p.2.1).re) fun κ hκ M₀ h =>
      continuousAt_osc (hu κ hκ M₀ h) hab _ _ Complex.continuous_re) hδ (h0 _)
  have h2 : ∀ p : {i // i ∈ S} × {i // i ∈ S},
      StableOn l C fun κ x => decide (oscOn a b (fun E => ((M κ x - (E : ℂ) • 1)⁻¹ p.1.1 p.2.1).im) ≤ κ * δ κ x) := fun p =>
    stableOn_le (hM.map (g := fun M : Matrix n n ℂ => oscOn a b fun E => ((M - (E : ℂ) • 1)⁻¹ p.1.1 p.2.1).im) fun κ hκ M₀ h =>
      continuousAt_osc (hu κ hκ M₀ h) hab _ _ Complex.continuous_im) hδ (h0 _)
  refine (StableOn.forall fun p => ((h1 p).prodMk (h2 p)).map fun q : Bool × Bool => q.1 && q.2).congr fun κ hκ => ?_
  obtain ⟨c, hc, h3⟩ := hbox κ hκ
  filter_upwards [h3, hkf κ hκ] with x h4 h5
  rw [h5]
  refine decide_eq_decide.2 (Iff.trans ?_ (entOsc_iff (h4.isUnit hc) S (κ * δ κ x) hab).symm)
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-! ## 2. The depth of the mesh -/

/-- **One fixed mesh is fine enough**, chosen with the limit matrix. -/
theorem mesh_eventually {κ : ℝ} {M₀ : Matrix n n ℂ} (ht : Tendsto (M κ) (l κ) (𝓝 M₀))
    (hbox : ∃ c > 0, ∀ᶠ x in l κ, IsBox c (M κ x)) (hkf : ∀ᶠ x in l κ, (kf κ x).val = κ) (hδ0 : ∃ c > 0, ∀ᶠ x in l κ, c ≤ δ κ x)
    (S : Finset n) : ∃ k : ℕ, ∀ᶠ x in l κ, MeshP (EntOsc (M κ x) S ((kf κ x).val * δ κ x)) k := by
  obtain ⟨c, hc, h1⟩ := hbox
  obtain ⟨d, hd, h2⟩ := hδ0
  have hκ : 0 < κ := by
    obtain ⟨x, hx⟩ := hkf.exists
    rw [← hx]; exact (kf κ x).pos
  have hu : ∀ E : ℝ, IsUnit (M₀ - (E : ℂ) • 1).det := (IsBox.of_tendsto hc ht h1).isUnit hc
  have hε : 0 < κ * d := mul_pos hκ hd
  obtain ⟨k, hk⟩ := exists_mesh M₀ S hu (half_pos hε)
  refine ⟨k, ?_⟩
  have h3 : ∀ j ∈ Finset.range (2 ^ k), ∀ᶠ x in l κ, EntOsc (M κ x) S ((kf κ x).val * δ κ x) (mesh k j) (mesh k (j + 1)) := by
    intro j hj
    have hab : mesh k j ≤ mesh k (j + 1) := (mesh_strictMono k (Nat.lt_succ_self j)).le
    have h4 := (entOsc_iff hu S _ hab).1 (hk j (Finset.mem_range.1 hj))
    have h5 : ∀ p : {i // i ∈ S} × {i // i ∈ S}, ∀ᶠ x in l κ,
        oscOn (mesh k j) (mesh k (j + 1)) (fun E => ((M κ x - (E : ℂ) • 1)⁻¹ p.1.1 p.2.1).re) < κ * d ∧
        oscOn (mesh k j) (mesh k (j + 1)) (fun E => ((M κ x - (E : ℂ) • 1)⁻¹ p.1.1 p.2.1).im) < κ * d := fun p =>
      ((((continuousAt_osc hu hab p.1.1 p.2.1 Complex.continuous_re).tendsto.comp ht).eventually_lt_const
        ((h4 p).1.trans_lt (half_lt_self hε)))).and
      ((((continuousAt_osc hu hab p.1.1 p.2.1 Complex.continuous_im).tendsto.comp ht).eventually_lt_const
        ((h4 p).2.trans_lt (half_lt_self hε))))
    filter_upwards [eventually_all.2 h5, h1, h2, hkf] with x h6 h7 h8 h9
    have h10 : κ * d ≤ κ * δ κ x := mul_le_mul_of_nonneg_left h8 hκ.le
    rw [h9]
    exact (entOsc_iff (h7.isUnit hc) S _ hab).2 fun p => ⟨(h6 p).1.le.trans h10, (h6 p).2.le.trans h10⟩
  exact ((Filter.eventually_all_finset _).2 h3).mono fun x hx j hj => hx j (Finset.mem_range.2 hj)

open Classical in
/-- The cuts in `[-8, 8]`, by the depth and the indices. -/
lemma cutsOf_band {Q : ℝ → ℝ → Prop} (A : Finset ℝ) {m : ℕ} (hm : m ≠ 0) (K : ℕ) (h : ∃ k, MeshP Q k) :
    ((cutsOf Q A m K).filter fun c => |c| ≤ 8) =
      (((Finset.range (3 * oldNum m K + 2)).image (PrefixLemma.gidx Q (mesh (leastD fun k => decide (MeshP Q k)))
        (2 ^ leastD fun k => decide (MeshP Q k)))).image (mesh (leastD fun k => decide (MeshP Q k)))).filter fun c => |c| ≤ 8 := by
  have hd : (leastD fun k => decide (MeshP Q k)) = Nat.find h := by
    have h' : ∃ k, decide (MeshP Q k) = true := h.imp fun _ => decide_eq_true
    unfold leastD
    rw [dite_eq_left h']
    exact Nat.find_congr' (by simp)
  rw [hd]
  unfold cutsOf
  rw [ite_eq_right hm, dite_eq_left h, Finset.filter_union, Finset.image_image]
  have he : ((A.filter fun e => 8 < |e|).filter fun c => |c| ≤ 8) = ∅ := by
    rw [Finset.filter_filter]
    exact Finset.filter_eq_empty_iff.2 fun c _ h => absurd h.1 (not_lt.2 h.2)
  rw [he, Finset.empty_union]
  rfl

/-! ## 3. The cuts -/

/-- **The resolvent cuts in `[-8, 8]` are eventually constant**, off countably many factors. -/
theorem cutsOn_matCuts (hM : TameOn l C M) (hbox : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, IsBox c (M κ x))
    (hkf : ∀ κ ∈ C, ∀ᶠ x in l κ, (kf κ x).val = κ) (hδ : TameOn l C δ) (hδ0 : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, c ≤ δ κ x)
    {S₀ : ℝ → X → Finset n} (hS : StableOn l C S₀) {K : ℝ → X → ℕ} (hK : StableOn l C K) :
    CutsOn l C fun κ x => matCuts (M κ x) (S₀ κ x) (kf κ x) (K κ x) (δ κ x) := by
  classical
  by_cases hn : Fintype.card n = 0
  · refine (cellOn_const (∅ : Finset ℝ)).congr fun κ _ => Eventually.of_forall fun x => ?_
    change _ = (matCuts (M κ x) (S₀ κ x) (kf κ x) (K κ x) (δ κ x)).filter _
    rw [matCuts_eq]; unfold cutsOf; rw [ite_eq_left hn, Finset.filter_empty]
  refine CellOn.bind (G := fun S κ x => (matCuts (M κ x) S (kf κ x) (K κ x) (δ κ x)).filter fun c => |c| ≤ 8)
    (cellOn_of_stable hS) fun S => ?_
  obtain ⟨C', hCe⟩ : ∃ C', C' = {κ ∈ C | ∀ᶠ x in l κ, S₀ κ x = S} := ⟨_, rfl⟩
  have hC : C' ⊆ C := fun κ h => by rw [hCe] at h; exact h.1
  rw [← hCe]
  replace hM := hM.mono hC; replace hδ := hδ.mono hC; replace hK := hK.mono hC
  replace hbox := fun κ hκ => hbox κ (hC hκ); replace hkf := fun κ hκ => hkf κ (hC hκ); replace hδ0 := fun κ hκ => hδ0 κ (hC hκ)
  obtain ⟨B, D, hB, hD, hlim⟩ := id hM
  refine CellOn.of_diff hB ?_
  have hC' : C' \ B ⊆ C' := sdiff_subset
  have hP : ∀ k, StableOn l (C' \ B) fun κ x => decide (MeshP (EntOsc (M κ x) S ((kf κ x).val * δ κ x)) k) := fun k => by
    refine (StableOn.forall (ι := Fin (2 ^ k)) fun j =>
      (stableOn_entOsc hM hbox hkf hδ hδ0 S (mesh k j) (mesh k (j + 1))).mono hC').congr fun κ _ => Eventually.of_forall fun x => ?_
    refine decide_eq_decide.2 ?_
    simp only [decide_eq_true_eq]
    exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.1 j.2⟩
  have hex : ∀ κ ∈ C' \ B, ∃ k, ∀ᶠ x in l κ, MeshP (EntOsc (M κ x) S ((kf κ x).val * δ κ x)) k := fun κ hκ =>
    let ⟨_, _, ht⟩ := hlim κ hκ.1 hκ.2
    mesh_eventually ht (hbox κ hκ.1) (hkf κ hκ.1) (hδ0 κ hκ.1) S
  have hd := StableOn.leastD hP fun κ hκ => (hex κ hκ).imp fun k hk => hk.mono fun x hx => decide_eq_true hx
  refine (CellOn.bind (K := fun κ x => leastD fun k => decide (MeshP (EntOsc (M κ x) S ((kf κ x).val * δ κ x)) k))
    (G := fun d κ x => (((Finset.range (3 * oldNum (Fintype.card n) (K κ x) + 2)).image
      (PrefixLemma.gidx (EntOsc (M κ x) S ((kf κ x).val * δ κ x)) (mesh d) (2 ^ d))).image (mesh d)).filter fun c => |c| ≤ 8)
    (cellOn_of_stable hd) fun d => ?_).congr fun κ hκ => ?_
  · have h1 : StableOn l (C' \ B) fun κ x k =>
        PrefixLemma.gidx (EntOsc (M κ x) S ((kf κ x).val * δ κ x)) (mesh d) (2 ^ d) k :=
      StableOn.gidx fun i _ j _ => (stableOn_entOsc hM hbox hkf hδ hδ0 S (mesh d i) (mesh d j)).mono hC'
    have h2 := (((hK.mono hC').prodMk h1).map fun q : ℕ × (ℕ → ℕ) =>
      (Finset.range (3 * oldNum (Fintype.card n) q.1 + 2)).image q.2).mono
        (C' := {κ ∈ C' \ B | ∀ᶠ x in l κ, (leastD fun k => decide (MeshP (EntOsc (M κ x) S ((kf κ x).val * δ κ x)) k)) = d})
        fun κ h => h.1
    exact (cellOn_of_stable h2).map fun T : Finset ℕ => (T.image (mesh d)).filter fun c => |c| ≤ 8
  · obtain ⟨k, hk⟩ := hex κ hκ
    filter_upwards [hk] with x hx
    rw [matCuts_eq, cutsOf_band _ hn _ ⟨k, hx⟩]

section Box

variable {L : ℝ → X → ℕ} [∀ κ x, NeZero (L κ x)] {Q : ∀ κ x, Finset (Torus3D (L κ x))} {y : ∀ κ x, Torus3D (L κ x) → ℂ}
  {f : ∀ κ x, n → Torus3D (L κ x)}

/-- **The cuts of a box in `[-8, 8]` are eventually constant.** The chart `f` contains the box, which may change with the horizon;
only its shape in the chart has to be eventually constant. -/
theorem cutsOn_boxCuts (hf : ∀ κ ∈ C, ∀ᶠ x in l κ, Function.Injective (f κ x) ∧ ∀ z ∈ Q κ x, ∃ i, f κ x i = z)
    (hQ : StableOn l C fun κ x (i : n) => decide (f κ x i ∈ Q κ x))
    (hadj : StableOn l C fun κ x (i j : n) => decide (torusAdj (L κ x) (f κ x i) (f κ x j)))
    (hy : ∀ i, TameOn l C fun κ x => y κ x (f κ x i))
    (hbox : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, ∀ (S : Finset n) (e : {i // i ∈ S} ≃ {z // z ∈ Q κ x}),
      IsBox c ((cutSchrodingerMat (L κ x) (Q κ x) (y κ x) 0).submatrix e e))
    (hkf : ∀ κ ∈ C, ∀ᶠ x in l κ, (kf κ x).val = κ) (hδ : TameOn l C δ) (hδ0 : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, c ≤ δ κ x)
    {A : ∀ κ x, Finset (Torus3D (L κ x))} (hA : ∀ i, StableOn l C fun κ x => decide (f κ x i ∈ A κ x))
    {K : ℝ → X → ℕ} (hK : StableOn l C K) :
    CutsOn l C fun κ x => boxCuts (kf κ x) (Q κ x) (A κ x) (y κ x) (K κ x) (δ κ x) := by
  refine CellOn.bind (K := fun κ x (i : n) => decide (f κ x i ∈ Q κ x))
    (G := fun _ κ x => (boxCuts (kf κ x) (Q κ x) (A κ x) (y κ x) (K κ x) (δ κ x)).filter fun c => |c| ≤ 8)
    (cellOn_of_stable hQ) fun m => ?_
  obtain ⟨S, hS⟩ : ∃ S : Finset n, S = Finset.univ.filter fun i => m i = true := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = {κ ∈ C | ∀ᶠ x in l κ, (fun i => decide (f κ x i ∈ Q κ x)) = m} := ⟨_, rfl⟩
  rw [← hC']
  have hC : C' ⊆ C := fun κ h => by rw [hC'] at h; exact h.1
  let M : ℝ → X → Matrix {i // i ∈ S} {i // i ∈ S} ℂ := fun κ x => Matrix.of fun i j =>
    (if i = j then y κ x (f κ x i.1) else 0) - if torusAdj (L κ x) (f κ x i.1) (f κ x j.1) then 1 else 0
  have hM : TameOn l C' M := by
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
  have hch : ∀ κ ∈ C', ∀ᶠ x in l κ, ∃ e : {i // i ∈ S} ≃ {z // z ∈ Q κ x}, ∀ i, (e i).1 = f κ x i.1 := fun κ hκ => by
    have h0 := hκ
    rw [hC'] at h0
    filter_upwards [hf κ h0.1, h0.2] with x h1 h2
    have h3 : ∀ i, i ∈ S ↔ f κ x i ∈ Q κ x := fun i => by
      rw [hS, Finset.mem_filter, ← h2]; simp
    refine ⟨Equiv.ofBijective (fun i => ⟨f κ x i.1, (h3 i.1).1 i.2⟩) ⟨fun i j h => ?_, fun z => ?_⟩, fun i => rfl⟩
    · exact Subtype.ext (h1.1 (congrArg Subtype.val h))
    · obtain ⟨i, hi⟩ := h1.2 z.1 z.2
      exact ⟨⟨i, (h3 i).2 (hi ▸ z.2)⟩, Subtype.ext hi⟩
  have hMe : ∀ κ x (e : {i // i ∈ S} ≃ {z // z ∈ Q κ x}), (∀ i, (e i).1 = f κ x i.1) →
      (cutSchrodingerMat (L κ x) (Q κ x) (y κ x) 0).submatrix e e = M κ x := fun κ x e h => by
    ext i j; rw [chart_apply, h, h]; rfl
  have hT : StableOn l C' fun κ x => Finset.univ.filter fun i : {i // i ∈ S} => f κ x i.1 ∈ A κ x :=
    (((StableOn.pi hA).mono hC).map fun T : n → Bool => Finset.univ.filter fun i : {i // i ∈ S} => T i.1 = true).congr fun κ _ =>
      Eventually.of_forall fun x => by simp
  refine CellOn.congr (cutsOn_matCuts hM (fun κ hκ => ?_) (fun κ hκ => hkf κ (hC hκ)) (hδ.mono hC) (fun κ hκ => hδ0 κ (hC hκ)) hT
    (hK.mono hC)) fun κ hκ => ?_
  · obtain ⟨c, hc, h1⟩ := hbox κ (hC hκ)
    refine ⟨c, hc, ?_⟩
    filter_upwards [h1, hch κ hκ] with x h2 ⟨e, h3⟩
    rw [← hMe κ x e h3]; exact h2 S e
  · filter_upwards [hch κ hκ] with x ⟨e, h3⟩
    unfold boxCuts
    rw [matCuts_equiv e (hMe κ x e h3) (S := Finset.univ.filter fun i : {i // i ∈ S} => f κ x i.1 ∈ A κ x)
      (fun i => by simp [h3]) (kf κ x) (K κ x) (δ κ x)]

end Box

end

end Anderson3D.PrefixLim
