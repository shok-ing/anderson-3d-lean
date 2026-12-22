import Anderson3D.GapALegalFormSchur

/-!
# Part A, O2: the endpoint Möbius decomposition from per-step sweep data

A sweep is a finite sequence of atomic steps on the port set `A ⊕ A` (bit ports, reserve ports).
Each step is a conversion (`K' = c K c + M`) or a deletion (`K' = Schur(K) + J`, where the record
`J` is defined by this identity through `recordJ`). Every step belongs to a tile. The hypotheses
are per step and per tile: the cumulative record of one tile is local on its test ports plus a
small far part. The conclusion is `K_out = q T (1 - w T)⁻¹ + E` with `T` the entering kernel (in
the total phase gauge) after elimination of the lost sites.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D
open AndersonTools
open scoped Matrix

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. The record of a deletion -/

/-- Pivot block `(K_VV)`. -/
def pivotBlock (V : Finset Ω) (K : Matrix Ω Ω ℂ) : Matrix {a // a ∈ V} {a // a ∈ V} ℂ :=
  fun u v => K u.1 v.1

/-- Deletion record `J = K' - T_V(K)` on the survivors `S'` (the formula of
`OrdinaryTile.localJIncrement`, on the global ports). -/
def recordJ (S' V : Finset Ω) (K K' : Matrix Ω Ω ℂ) : Matrix Ω Ω ℂ := fun a b =>
  if a ∈ S' ∧ b ∈ S' then
    (K' a b - K a b) - ∑ u : {v // v ∈ V}, ∑ v : {v // v ∈ V}, K a u.1 * (1 - pivotBlock V K)⁻¹ u v * K v.1 b
  else 0

omit [Fintype Ω] in
lemma recordJ_supp (S' V : Finset Ω) (K K' : Matrix Ω Ω ℂ) : SuppOn S' (recordJ S' V K K') :=
  fun a b h => by by_contra hc; exact h (by simp only [recordJ, hc, ↓reduceIte])

/-- Pivot blocks of a shifted-ball kernel are invertible. -/
theorem pivot_isUnit {K : Matrix Ω Ω ℂ} {ρ : ℝ} (hρ1 : ρ < 1) (hB : Ball K ρ) (V : Finset Ω) :
    IsUnit (1 - pivotBlock V K).det := by
  apply ResetGeom.isUnit_det_of_mulVec_injective
  intro w hw
  let w' : Ω → ℂ := fun i => if h : i ∈ V then w ⟨i, h⟩ else 0
  have hK : ∀ i (hi : i ∈ V), (K *ᵥ w') i = (pivotBlock V K *ᵥ w) ⟨i, hi⟩ := by
    intro i hi
    simp only [Matrix.mulVec, dotProduct, pivotBlock]
    rw [← Finset.sum_subset (Finset.subset_univ V) (fun j _ hj => by simp [w', hj]),
      ← Finset.sum_coe_sort V]
    exact Finset.sum_congr rfl fun j _ => by simp [w', j.2]
  have h := ext_norm_le (S := Vᶜ) (u := w') (v := 0) hρ1 hB
    (fun i hi => by simp [w', Finset.mem_compl.mp hi])
    (fun i hi => by
      have hiV : i ∈ V := by simpa using hi
      have h1 := congrFun hw ⟨i, hiV⟩
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply] at h1
      rw [hK i hiV, ← sub_eq_zero.mp h1]; simp [w', hiV])
  rw [Traces.vecNorm_zero, mul_zero] at h
  have h0 : Traces.vecNormSq w' = 0 := by
    rw [← Traces.vecNorm_sq, le_antisymm h (Traces.vecNorm_nonneg w')]; norm_num
  have h1 := (Replay.vecNormSq_eq_zero_iff w').mp h0
  funext i
  have := congrFun h1 i.1; simpa [w', i.2] using this

/-- A deletion with the record `recordJ` is a `DelStep`. -/
theorem delStep_recordJ {S S' : Finset Ω} (hSS : S' ⊆ S) {K K' : Matrix Ω Ω ℂ}
    (hu : IsUnit (1 - pivotBlock (S \ S') K).det) : DelStep S S' K (recordJ S' (S \ S') K K') K' := by
  intro v hv
  set V := S \ S' with hV
  let g : {a // a ∈ V} → ℂ := fun a => (K *ᵥ v) a.1
  let w : {a // a ∈ V} → ℂ := (1 - pivotBlock V K)⁻¹ *ᵥ g
  let w' : Ω → ℂ := fun i => if h : i ∈ V then w ⟨i, h⟩ else 0
  have hw : (1 - pivotBlock V K) *ᵥ w = g := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hKw : ∀ i, (K *ᵥ w') i = ∑ a : {a // a ∈ V}, K i a.1 * w a := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ V) (fun j _ hj => by simp [w', hj]),
      ← Finset.sum_coe_sort V]
    exact Finset.sum_congr rfl fun j _ => by simp [w', j.2]
  refine ⟨v + w', fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi hi' => ?_⟩
  · have h1 : i ∉ S' := fun h => hi (hSS h)
    have h2 : i ∉ V := fun h => hi (Finset.mem_sdiff.mp h).1
    simp [w', hv i h1, h2]
  · have h2 : i ∉ V := fun h => (Finset.mem_sdiff.mp h).2 hi
    simp [w', h2]
  · rw [Matrix.mulVec_add, Pi.add_apply, hKw]
    have hJ : (recordJ S' V K K' *ᵥ v) i =
        (K' *ᵥ v) i - (K *ᵥ v) i - ∑ a : {a // a ∈ V}, K i a.1 * w a := by
      have hw_eq : ∑ a : {a // a ∈ V}, K i a.1 * w a =
          ∑ b, (∑ a : {a // a ∈ V}, ∑ c : {a // a ∈ V},
            K i a.1 * (1 - pivotBlock V K)⁻¹ a c * K c.1 b) * v b := by
        simp only [w, g, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs => enter [2, c]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
      rw [hw_eq]
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ S'
      · simp only [recordJ, hi, hb, and_self, ↓reduceIte]; ring
      · simp [hv b hb]
    rw [hJ]; ring
  · have hiV : i ∈ V := Finset.mem_sdiff.mpr ⟨hi, hi'⟩
    have h1 := congrFun hw ⟨i, hiV⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at h1
    have h2 : (pivotBlock V K *ᵥ w) ⟨i, hiV⟩ = ∑ a : {a // a ∈ V}, K i a.1 * w a := rfl
    rw [Matrix.mulVec_add, Pi.add_apply, hKw, ← h2]
    have h3 : w' i = w ⟨i, hiV⟩ := by simp [w', hiV]
    have h4 : g ⟨i, hiV⟩ = (K *ᵥ v) i := rfl
    rw [Pi.add_apply, hv i hi', h3, ← h4, ← h1]; ring

/-! ## 2. Sequences of steps -/

/-- Kernel data of a sweep: number of steps, alive ports `S k`, kernels `K k` (zero off `S k`),
conversion factors `c k` of step `k`. -/
structure PhaseSeq (Ω : Type*) where
  n : ℕ
  S : ℕ → Finset Ω
  K : ℕ → Matrix Ω Ω ℂ
  c : ℕ → Ω → ℂ

namespace PhaseSeq

variable (Q : PhaseSeq Ω)

/-- Record of step `k`. If no port is deleted it is the conversion error `K' - c K c`, otherwise the
Schur deletion record. -/
def stepRec (k : ℕ) : Matrix Ω Ω ℂ :=
  if Q.S (k + 1) = Q.S k then
    Matrix.of fun i j => if i ∈ Q.S k ∧ j ∈ Q.S k then Q.K (k + 1) i j - Q.c k i * Q.K k i j * Q.c k j else 0
  else recordJ (Q.S (k + 1)) (Q.S k \ Q.S (k + 1)) (Q.K k) (Q.K (k + 1))

/-- Accumulated record of the `j` steps after step `b`, in the gauge at its end. -/
def errFrom (b : ℕ) : ℕ → Matrix Ω Ω ℂ
  | 0 => 0
  | j + 1 => Matrix.diagonal (Q.c (b + j)) * errFrom b j * Matrix.diagonal (Q.c (b + j)) +
      Q.stepRec (b + j)

/-- Product of the conversion factors of the `j` steps after step `b`. -/
def cumFrom (b : ℕ) : ℕ → Ω → ℂ
  | 0 => 1
  | j + 1 => fun i => Q.c (b + j) i * cumFrom b j i

/-- Structural laws of the steps: ports are only deleted; a step either deletes ports or converts;
conversions act on alive ports. -/
structure Laws : Prop where
  start : ∀ i, i ∈ Q.S 0
  anti : ∀ k < Q.n, Q.S (k + 1) ⊆ Q.S k
  c_ne : ∀ k < Q.n, ∀ i, Q.c k i ≠ 0
  c_off : ∀ k < Q.n, ∀ i ∉ Q.S k, Q.c k i = 1
  c_del : ∀ k < Q.n, Q.S (k + 1) ≠ Q.S k → Q.c k = 1

/-- Total kernel before elimination, in the current gauge. -/
def tot (k : ℕ) : Matrix Ω Ω ℂ :=
  Matrix.diagonal (Q.cumFrom 0 k) * Q.K 0 * Matrix.diagonal (Q.cumFrom 0 k) + Q.errFrom 0 k

lemma diag_congr_mul (a b : Ω → ℂ) (X : Matrix Ω Ω ℂ) :
    Matrix.diagonal (fun i => a i * b i) * X * Matrix.diagonal (fun i => a i * b i) =
      Matrix.diagonal a * (Matrix.diagonal b * X * Matrix.diagonal b) * Matrix.diagonal a := by
  have h : Matrix.diagonal (fun i => a i * b i) = Matrix.diagonal a * Matrix.diagonal b :=
    (Matrix.diagonal_mul_diagonal a b).symm
  have h' : Matrix.diagonal (fun i => a i * b i) = Matrix.diagonal b * Matrix.diagonal a := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; ring
  conv_lhs => enter [2]; rw [h']
  rw [h]; simp only [mul_assoc]

omit [Fintype Ω] in
lemma diagonal_one_fun : Matrix.diagonal (1 : Ω → ℂ) = 1 := Matrix.diagonal_one

lemma tot_succ (k : ℕ) : Q.tot (k + 1) =
    Matrix.diagonal (Q.c k) * Q.tot k * Matrix.diagonal (Q.c k) + Q.stepRec k := by
  unfold tot
  simp only [cumFrom, errFrom, zero_add]
  rw [diag_congr_mul, mul_add, add_mul, add_assoc]

/-- **Elimination identity**: if every deletion pivot is invertible,
`1 - K_k` is the Schur complement of `1 - C K_0 C - 𝓔_k` at every prefix. -/
theorem schurRel_prefix (hL : Q.Laws)
    (hpiv : ∀ k < Q.n, IsUnit (1 - pivotBlock (Q.S k \ Q.S (k + 1)) (Q.K k)).det) :
    ∀ k ≤ Q.n, SchurRel (Q.S k) (Q.tot k) (Q.K k) := by
  intro k
  induction k with
  | zero =>
    intro _
    have : Q.tot 0 = Q.K 0 := by
      simp only [tot, cumFrom, errFrom, diagonal_one_fun, Matrix.one_mul, Matrix.mul_one, add_zero]
    rw [this]; exact SchurRel.refl hL.start _
  | succ k ih =>
    intro hk
    have hk' : k < Q.n := hk
    have h := ih hk'.le
    rw [tot_succ]
    by_cases hS : Q.S (k + 1) = Q.S k
    · rw [hS]
      refine h.conv (Q.c k) (hL.c_ne k hk') (hL.c_off k hk') ?_ ?_
      · intro i j hij; by_contra hc; exact hij (by simp only [stepRec, hS, ↓reduceIte, Matrix.of_apply, hc])
      · intro i hi j hj; simp only [stepRec, hS, ↓reduceIte, Matrix.of_apply, hi, hj, and_self]; ring
    · have hr : Q.stepRec k = recordJ (Q.S (k + 1)) (Q.S k \ Q.S (k + 1)) (Q.K k) (Q.K (k + 1)) := by
        unfold stepRec; rw [ite_eq_right hS]
      rw [hr, hL.c_del k hk' hS, diagonal_one_fun, Matrix.one_mul, Matrix.mul_one]
      exact h.del (hL.anti k hk') (recordJ_supp _ _ _ _) (delStep_recordJ (hL.anti k hk') (hpiv k hk'))

/-- Splitting the accumulated record at an intermediate step. -/
lemma errFrom_add (b j l : ℕ) : Q.errFrom b (j + l) =
    Matrix.diagonal (Q.cumFrom (b + j) l) * Q.errFrom b j * Matrix.diagonal (Q.cumFrom (b + j) l) +
      Q.errFrom (b + j) l := by
  induction l with
  | zero => simp only [cumFrom, errFrom, diagonal_one_fun, Matrix.one_mul, Matrix.mul_one, add_zero]
  | succ l ih =>
    rw [← add_assoc]
    simp only [cumFrom, errFrom]
    rw [ih, diag_congr_mul, mul_add, add_mul, add_assoc, ← add_assoc b j l]

omit [Fintype Ω] [DecidableEq Ω] in
lemma cumFrom_add (b j l : ℕ) :
    Q.cumFrom b (j + l) = fun i => Q.cumFrom (b + j) l i * Q.cumFrom b j i := by
  induction l with
  | zero => funext i; simp [cumFrom]
  | succ l ih => funext i; rw [← add_assoc]; simp only [cumFrom]; rw [ih, ← add_assoc]; ring

/-- **Decomposition into tiles**: with tile boundaries `bd 0 = 0 ≤ bd 1 ≤ … ≤ bd N`, the total
record is the sum of the tile records in their own gauges, pulled forward by later conversions. -/
lemma errFrom_tiles (bd : ℕ → ℕ) (h0 : bd 0 = 0) (hmono : Monotone bd) (N m : ℕ) (hm : bd N ≤ m) :
    Matrix.diagonal (Q.cumFrom (bd N) (m - bd N)) * Q.errFrom 0 (bd N) *
        Matrix.diagonal (Q.cumFrom (bd N) (m - bd N)) =
      ∑ a ∈ Finset.range N, Matrix.diagonal (Q.cumFrom (bd (a + 1)) (m - bd (a + 1))) *
        Q.errFrom (bd a) (bd (a + 1) - bd a) *
          Matrix.diagonal (Q.cumFrom (bd (a + 1)) (m - bd (a + 1))) := by
  induction N with
  | zero => simp [h0, errFrom]
  | succ N ih =>
    have hb : bd N ≤ bd (N + 1) := hmono (Nat.le_succ N)
    rw [Finset.sum_range_succ, ← ih (hb.trans hm)]
    have e1 : bd N + (bd (N + 1) - bd N) = bd (N + 1) := by omega
    have e2 : Q.errFrom 0 (bd (N + 1)) =
        Matrix.diagonal (Q.cumFrom (bd N) (bd (N + 1) - bd N)) * Q.errFrom 0 (bd N) *
          Matrix.diagonal (Q.cumFrom (bd N) (bd (N + 1) - bd N)) +
            Q.errFrom (bd N) (bd (N + 1) - bd N) := by
      have h := Q.errFrom_add 0 (bd N) (bd (N + 1) - bd N)
      rw [e1, zero_add] at h; exact h
    have e3 : Q.cumFrom (bd N) (m - bd N) =
        fun i => Q.cumFrom (bd (N + 1)) (m - bd (N + 1)) i * Q.cumFrom (bd N) (bd (N + 1) - bd N) i := by
      have h := Q.cumFrom_add (bd N) (bd (N + 1) - bd N) (m - bd (N + 1))
      rw [e1, show bd (N + 1) - bd N + (m - bd (N + 1)) = m - bd N by omega] at h; exact h
    rw [e2, e3, diag_congr_mul, mul_add, add_mul]

/-- Far parts of the tiles, bounded entrywise by `F a`, with volume-free row and column sums over all
tiles together. -/
structure FarSum (N : ℕ) (F : ℕ → Ω → Ω → ℝ) (δ : ℝ) : Prop where
  nn : 0 ≤ δ
  F_nn : ∀ a p q, 0 ≤ F a p q
  row : ∀ p, ∑ q, ∑ a ∈ Finset.range N, F a p q ≤ δ
  col : ∀ q, ∑ p, ∑ a ∈ Finset.range N, F a p q ≤ δ

omit [DecidableEq Ω] in
/-- Schur test for the sum of the far parts, in any gauges bounded by `Bc`. -/
lemma FarSum.opNorm {N : ℕ} {F : ℕ → Ω → Ω → ℝ} {δ Bc : ℝ} (h : FarSum N F δ)
    (X : ℕ → Matrix Ω Ω ℂ) (hX : ∀ a < N, ∀ p q, ‖X a p q‖ ≤ Bc ^ 2 * F a p q) :
    Traces.OpNormLe (∑ a ∈ Finset.range N, X a) (Bc ^ 2 * δ) := by
  have hent : ∀ p q, ‖(∑ a ∈ Finset.range N, X a) p q‖ ≤ Bc ^ 2 * ∑ a ∈ Finset.range N, F a p q :=
    fun p q => by
      rw [Matrix.sum_apply, Finset.mul_sum]
      exact (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun a ha => hX a (Finset.mem_range.mp ha) p q)
  have hd : 0 ≤ Bc ^ 2 * δ := mul_nonneg (sq_nonneg _) h.nn
  have h1 := ResetGeom.opNormLe_of_row_col_sum (∑ a ∈ Finset.range N, X a) hd hd
    (fun p => (Finset.sum_le_sum fun q _ => hent p q).trans (by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h.row p) (sq_nonneg _)))
    (fun q => (Finset.sum_le_sum fun p _ => hent p q).trans (by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h.col q) (sq_nonneg _)))
  rwa [Real.sqrt_mul_self hd] at h1

/-- **Per-tile record bounds of a successful sweep.** Tile `a` owns the steps from `bd a` to
`bd (a + 1)`. Its accumulated record (conversion offset plus deletion records, in its own gauge) is
a part on its test ports `Qa a` of norm `≤ ε_J` plus a far part bounded by `F a`. -/
structure TileRecords (N : ℕ) (bd : ℕ → ℕ) (Qa : ℕ → Finset Ω) (ε_J : ℝ) (F : ℕ → Ω → Ω → ℝ) (δ : ℝ) : Prop where
  bd_zero : bd 0 = 0
  bd_mono : Monotone bd
  bd_last : bd N = Q.n
  far : FarSum N F δ
  split : ∀ a < N, ∃ Jl Jf : Matrix Ω Ω ℂ, Q.errFrom (bd a) (bd (a + 1) - bd a) = Jl + Jf ∧
    SuppOn (Qa a) Jl ∧ Traces.OpNormLe Jl ε_J ∧ ∀ p q, ‖Jf p q‖ ≤ F a p q

omit [DecidableEq Ω] in
lemma opNormLe_sum {κ : Type*} (s : Finset κ) (X : κ → Matrix Ω Ω ℂ) (e : κ → ℝ)
    (h : ∀ a ∈ s, Traces.OpNormLe (X a) (e a)) : Traces.OpNormLe (∑ a ∈ s, X a) (∑ a ∈ s, e a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun v => ?_⟩
    simp only [Finset.sum_empty, Matrix.zero_mulVec, zero_mul]
    exact le_of_eq Traces.vecNorm_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Traces.opNormLe_add (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- **Bounded-overlap summation of the tile records.**
-/
theorem errFrom_norm_le {N : ℕ} {bd : ℕ → ℕ} {Qa : ℕ → Finset Ω} {ε_J Bc : ℝ} {F : ℕ → Ω → Ω → ℝ} {δ : ℝ} {M_ov : ℕ}
    (h : Q.TileRecords N bd Qa ε_J F δ) (hεJ : 0 ≤ ε_J) (hBc : 0 ≤ Bc)
    (hc : ∀ k ≤ Q.n, ∀ i, ‖Q.cumFrom k (Q.n - k) i‖ ≤ Bc)
    (hov : ∀ p : Ω, ((Finset.range N).filter fun a => p ∈ Qa a).card ≤ M_ov) :
    Traces.OpNormLe (Q.errFrom 0 Q.n) (Bc ^ 2 * (M_ov * ε_J + δ)) := by
  have hsplit := h.split
  choose! Jl Jf hJ hsupp hl hf using hsplit
  set G : ℕ → Matrix Ω Ω ℂ := fun a => Matrix.diagonal (Q.cumFrom (bd (a + 1)) (Q.n - bd (a + 1)))
  have hbd : ∀ a < N, bd (a + 1) ≤ Q.n := fun a ha => h.bd_last ▸ h.bd_mono (by omega)
  have htot : Q.errFrom 0 Q.n = (∑ a ∈ Finset.range N, G a * Jl a * G a) +
      ∑ a ∈ Finset.range N, G a * Jf a * G a := by
    have h1 := Q.errFrom_tiles bd h.bd_zero h.bd_mono N Q.n h.bd_last.le
    rw [h.bd_last, Nat.sub_self] at h1
    simp only [cumFrom, diagonal_one_fun, Matrix.one_mul, Matrix.mul_one] at h1
    rw [h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha => by
      rw [hJ a (Finset.mem_range.mp ha), mul_add, add_mul]
  have hG : ∀ a < N, ∀ X : Matrix Ω Ω ℂ, ∀ e, Traces.OpNormLe X e →
      Traces.OpNormLe (G a * X * G a) (Bc ^ 2 * e) := fun a ha X e hX =>
    Traces.opNormLe_mono (SweepCommit.pullback_diag_congr_opNorm _ _ X hBc hBc
      (hc _ (hbd a ha)) (hc _ (hbd a ha)) hX) (le_of_eq (by ring))
  have hloc : Traces.OpNormLe (∑ a ∈ Finset.range N, G a * Jl a * G a) (M_ov * (Bc ^ 2 * ε_J)) := by
    rw [← Finset.sum_coe_sort (Finset.range N) fun a => G a * Jl a * G a]
    refine SweepCommit.bounded_overlap_opNorm_sum (fun a : Finset.range N => Qa a.1) _
      (mul_nonneg (sq_nonneg _) hεJ) ?_ (fun a => hG _ (Finset.mem_range.mp a.2) _ _
        (hl _ (Finset.mem_range.mp a.2))) ?_
    · intro a i j hij
      refine hsupp a.1 (Finset.mem_range.mp a.2) i j fun h0 => hij ?_
      simp only [G, Matrix.mul_diagonal, Matrix.diagonal_mul, h0, mul_zero, zero_mul]
    · intro p
      refine le_trans (le_of_eq ?_) (hov p)
      refine Finset.card_bij (fun a _ => a.1) (fun a ha => ?_) (fun a _ b _ hab => Subtype.ext hab)
        (fun b hb => ?_)
      · exact Finset.mem_filter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hb
        exact ⟨⟨b, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
  have hfar := h.far.opNorm (fun a => G a * Jf a * G a) fun a ha p q => by
    simp only [G, Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul]
    have h1 := hc _ (hbd a ha) p
    have h2 := hc _ (hbd a ha) q
    calc _ ≤ Bc * F a p q * Bc := mul_le_mul (mul_le_mul h1 (hf a ha p q) (norm_nonneg _) hBc) h2
          (norm_nonneg _) (mul_nonneg hBc (h.far.F_nn a p q))
      _ = _ := by ring
  rw [htot]
  refine Traces.opNormLe_mono (Traces.opNormLe_add hloc hfar) (le_of_eq ?_)
  ring

end PhaseSeq

end

end Anderson3D.GapALegalForm
