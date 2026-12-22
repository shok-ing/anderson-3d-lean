import Anderson3D.Defs
import AndersonTools.Replay
import AndersonTools.Traces
import AndersonTools.Freedman

/-!
# Anderson3D Ordinary Sweep, First-Crossing Equivalence, Rollback & Simultaneous Multi-Block Commit

Formalization of:
* the sweep over the tiles (Section 8 of the spectral paper)
* the simultaneous commit (Section 10 of the spectral paper)

## Contents
1. **Exact Shadow Coordinate Updates & Woodbury Transfer**:
   coupled invariant `κ_i = 1/r_i + a_i`, conversion diagonal preservation, exact subblock
   Woodbury resolvent identity, unconditional inverse perturbation bounds in both
   directions, and local-to-shadow Green comparison including the prospective crossing step.
2. **First-Crossing Stopping Rules & Forward/Reverse Equivalence**:
   exact stopping-time ordering `τ_inner ≤ τ_local ≤ τ_global`, deterministic soundness of
   locally accepted prefixes, probabilistic reduction of local alarms to exact inner alarms
   on globally legal strict prefixes, and concrete threshold transfers.
3. **Exact Rollback Determinism, Unread Independence & Finite Auxiliary Search**:
   exact rollback of failed trials (reverting numerical edits including preconversions while
   marking the enlarged tile pending), zero-leakage unread-coordinate independence on
   `AdaptiveTree` / `FiniteProductSpace`, and deterministic lexicographically-first admissible
   auxiliary seed existence and selection.
4. **Grid-Cube Coloring, Bounded-Overlap Summation & Endpoint Rescaling**:
   periodic `m³`-coloring on `Torus3D` with exact same-color separation and bounded overlap,
   volume-free bounded-overlap operator/form summation, scalar and color-by-color defect
   accumulation, and sweep-endpoint rescaling with sharp port-duality slack.
5. **Simultaneous Multi-Block Commit: Separation, Snapshot Invariance & Survivor Bounds**:
   disjoint padded cut boxes, snapshot invariance across arbitrary subsets of committed groups,
   commit exponent margins, complex-symmetric Schur test, complex-square `O(t^{s/2})` error,
   `ℓ⁴` fourth-sum propagation, and weighted defect bound `O(t^{0.60 δ})`.
6. **Discrete Cube Poincaré, Grid-Cube Mean Extension & Simultaneous Real Form Comparison**:
   unconditional 1D/3D discrete cube Poincaré inequalities, subcube mean comparison `O(R⁻¹ ‖∇v‖²)`,
   variational Schur trace and grid-cube mean extension, simultaneous surviving + incident form
   comparison, and trace duality with zero padding.
7. **Second Reset Compatibility & One-Stage Deterministic Closure**:
   slack absorption of second-reset perturbations and master stage-closure theorem.
-/

namespace Anderson3D.SweepCommit

open scoped BigOperators Matrix ComplexOrder
open AndersonTools

noncomputable section

/-!
================================================================================
## Section 1: Exact Shadow Coordinate Updates & Woodbury Transfer
================================================================================
-/

section ShadowTransfer

/-- Coupled variable update `r ↦ r / (1 - Δ r)` keeping `κ = 1/r + a` invariant. -/
def coupledUpdate (r Δ : ℂ) : ℂ :=
  r / (1 - Δ * r)

/-- Exact invariance of the coupled coordinate `κ = 1/r + a` under `r ↦ r/(1 - Δ r), a ↦ a + Δ`. -/
theorem coupledUpdate_preserves_kappa (r a Δ : ℂ) (hr : r ≠ 0) :
    (coupledUpdate r Δ)⁻¹ + (a + Δ) = r⁻¹ + a := by
  unfold coupledUpdate
  rw [inv_div]
  field_simp [hr]
  ring

/-- Auxiliary conversion coordinate `r^a = (a^a - y) / t_i` preserving diagonal `y`. -/
def auxConvR (a_aux t_i : ℝ) (y : ℂ) : ℂ :=
  ((a_aux : ℂ) - y) / (t_i : ℂ)

/-- Conversion preserves the physical diagonal `y = a^a - t_i r^a` identically. -/
theorem auxConvR_preserves_diag (a_aux t_i : ℝ) (ht : t_i ≠ 0) (y : ℂ) :
    (a_aux : ℂ) - (t_i : ℂ) * auxConvR a_aux t_i y = y := by
  unfold auxConvR
  have htc : (t_i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  field_simp [htc]
  ring

/-- Because stored and exact shadows share `a^a` and `t_i`, the error `r̂^a - r^a` equals
`-(ŷ - y) / t_i` = `r̂ - r` identically across conversion. -/
theorem auxConvR_diff_eq (a_aux t_i : ℝ) (ht : t_i ≠ 0) (r rHat a : ℂ) :
    let y : ℂ := a - (t_i : ℂ) * r
    let yHat : ℂ := a - (t_i : ℂ) * rHat
    auxConvR a_aux t_i yHat - auxConvR a_aux t_i y = rHat - r := by
  intro y yHat
  unfold auxConvR
  have htc : (t_i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  dsimp only [y, yHat]
  field_simp [htc]
  ring

/-- Off-diagonal conversion congruence factor `c_i = √(ℓ / A)` has squared modulus bounded when
`‖ℓ / A - 1‖ ≤ ε`. -/
theorem conversion_congr_factor_bound {c : ℂ} {ε : ℝ} (hc : ‖c - 1‖ ≤ ε) :
    1 - ε ≤ ‖c‖ ∧ ‖c‖ ≤ 1 + ε := by
  have h1 : ‖c‖ - ‖(1 : ℂ)‖ ≤ ‖c - 1‖ := norm_sub_norm_le c 1
  have h2 : ‖(1 : ℂ)‖ - ‖c‖ ≤ ‖(1 : ℂ) - c‖ := norm_sub_norm_le 1 c
  rw [norm_sub_rev] at h2
  simp only [norm_one] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-! ### 1A. Subblock Embedding & Exact Woodbury Identity -/

section WoodburySubblock

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Column restriction of `G : Matrix Ω Ω ℂ` to columns in `S : Finset Ω`. -/
def colsSub (G : Matrix Ω Ω ℂ) (S : Finset Ω) : Matrix Ω {i // i ∈ S} ℂ :=
  fun i j => G i j.1

/-- Row restriction of `G : Matrix Ω Ω ℂ` to rows in `S : Finset Ω`. -/
def rowsSub (G : Matrix Ω Ω ℂ) (S : Finset Ω) : Matrix {i // i ∈ S} Ω ℂ :=
  fun i j => G i.1 j

/-- Inclusion matrix `E_S : Matrix Ω S ℂ` with `(E_S)_{i, j} = δ_{i, j.1}`. -/
def inclMat (S : Finset Ω) : Matrix Ω {i // i ∈ S} ℂ :=
  fun i j => if i = j.1 then 1 else 0

/-- Embed a block matrix `D_S : Matrix S S ℂ` by zero outside `S × S`. -/
def embedBlock (S : Finset Ω) (D_S : Matrix {i // i ∈ S} {i // i ∈ S} ℂ) : Matrix Ω Ω ℂ :=
  fun i j => if hi : i ∈ S then if hj : j ∈ S then D_S ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

lemma mul_inclMat_eq_colsSub (G : Matrix Ω Ω ℂ) (S : Finset Ω) :
    G * inclMat S = colsSub G S := by
  ext i j
  simp only [Matrix.mul_apply, inclMat, colsSub, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma inclMat_transpose_mul_eq_rowsSub (G : Matrix Ω Ω ℂ) (S : Finset Ω) :
    (inclMat S)ᵀ * G = rowsSub G S := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, inclMat, rowsSub, ite_mul, one_mul, zero_mul]
  have hswap : ∀ k : Ω, (if k = i.1 then G k j else 0) = if i.1 = k then G k j else 0 := by
    intro k; by_cases h : k = i.1
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hswap]
  simp

omit [Fintype Ω] in
lemma embedBlock_eq_incl_mul (S : Finset Ω) (D_S : Matrix {i // i ∈ S} {i // i ∈ S} ℂ) :
    embedBlock S D_S = inclMat S * D_S * (inclMat S)ᵀ := by
  ext i j
  simp only [embedBlock, Matrix.mul_apply, Matrix.transpose_apply, inclMat]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · simp only [hi, hj, ↓reduceDIte]
      have h1 : ∀ x : {k // k ∈ S},
          (∑ y : {k // k ∈ S}, (if i = y.1 then (1 : ℂ) else 0) * D_S y x) = D_S ⟨i, hi⟩ x := by
        intro x
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro y _ hy
          have hne : i ≠ y.1 := fun h => hy (Subtype.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro x _ hx
        have hne : j ≠ x.1 := fun h => hx (Subtype.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hi, hj, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : j ≠ x.1 := fun h => hj (h ▸ x.2)
      simp [hne]
  · simp only [hi, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0 : (∑ y : {k // k ∈ S}, (if i = y.1 then (1 : ℂ) else 0) * D_S y x) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne : i ≠ y.1 := fun h => hi (h ▸ y.2)
      simp [hne]
    rw [h0, zero_mul]

lemma rowsSub_mul_colsSub_eq (G₀ : Matrix Ω Ω ℂ) (S : Finset Ω) :
    (inclMat S)ᵀ * (G₀ * inclMat S) = Traces.submat G₀ S S := by
  rw [mul_inclMat_eq_colsSub]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, inclMat, colsSub, Traces.submat,
    ite_mul, one_mul, zero_mul]
  have hswap : ∀ k : Ω, (if k = i.1 then G₀ k j.1 else 0) = if i.1 = k then G₀ k j.1 else 0 := by
    intro k; by_cases h : k = i.1
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hswap]
  simp

/-- **Exact Subblock Woodbury Resolvent Identity**:
For ANY entering Green matrix `G₀` and cumulative diagonal/block change `D_S` supported on `S`,
if `(1 + G₀ * embedBlock S D_S) * G = G₀` and `(1 + G₀_{SS} * D_S) * M_inv = 1`, then
`G = G₀ - G₀_{:S} * D_S * M_inv * G₀_{S:}`. -/
theorem woodbury_subblock_resolvent (G₀ G : Matrix Ω Ω ℂ) (S : Finset Ω)
    (D_S M_inv : Matrix {i // i ∈ S} {i // i ∈ S} ℂ)
    (hres : (1 + G₀ * embedBlock S D_S) * G = G₀)
    (hM : (1 + Traces.submat G₀ S S * D_S) * M_inv = 1) :
    G = G₀ - colsSub G₀ S * D_S * M_inv * rowsSub G₀ S := by
  have hM_left : M_inv * (1 + Traces.submat G₀ S S * D_S) = 1 :=
    Replay.matrix_mul_eq_one_comm _ _ hM
  have hG_expand : G + G₀ * embedBlock S D_S * G = G₀ := by
    simpa [Matrix.add_mul, Matrix.one_mul] using hres
  have hE_G : G₀ * embedBlock S D_S * G = colsSub G₀ S * D_S * rowsSub G S := by
    rw [embedBlock_eq_incl_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_inclMat_eq_colsSub, Matrix.mul_assoc (colsSub G₀ S * D_S),
      inclMat_transpose_mul_eq_rowsSub]
  have hrows : (1 + Traces.submat G₀ S S * D_S) * rowsSub G S = rowsSub G₀ S := by
    calc
      (1 + Traces.submat G₀ S S * D_S) * rowsSub G S
          = rowsSub G S + (inclMat S)ᵀ * (G₀ * inclMat S) * D_S * rowsSub G S := by
            rw [Matrix.add_mul, Matrix.one_mul, rowsSub_mul_colsSub_eq, Matrix.mul_assoc]
      _ = (inclMat S)ᵀ * (G + G₀ * embedBlock S D_S * G) := by
            rw [hE_G, Matrix.mul_add, inclMat_transpose_mul_eq_rowsSub, mul_inclMat_eq_colsSub]
            simp only [Matrix.mul_assoc]
      _ = (inclMat S)ᵀ * G₀ := by rw [hG_expand]
      _ = rowsSub G₀ S := inclMat_transpose_mul_eq_rowsSub G₀ S
  have hrows_solve : rowsSub G S = M_inv * rowsSub G₀ S := by
    calc
      rowsSub G S = 1 * rowsSub G S := (Matrix.one_mul _).symm
      _ = (M_inv * (1 + Traces.submat G₀ S S * D_S)) * rowsSub G S := by rw [hM_left]
      _ = M_inv * ((1 + Traces.submat G₀ S S * D_S) * rowsSub G S) := by rw [Matrix.mul_assoc]
      _ = M_inv * rowsSub G₀ S := by rw [hrows]
  rw [hE_G, hrows_solve] at hG_expand
  have hsub : G = G₀ - colsSub G₀ S * D_S * (M_inv * rowsSub G₀ S) :=
    eq_sub_of_add_eq hG_expand
  simpa [Matrix.mul_assoc] using hsub

/-- Connection to `AndersonTools.Replay.woodbury_resolvent_inv`:
`(1 + G₀ * embedBlock S D_S)⁻¹ = 1 - G * embedBlock S D_S`. -/
theorem woodbury_full_inv_eq (G₀ G : Matrix Ω Ω ℂ) (S : Finset Ω)
    (D_S : Matrix {i // i ∈ S} {i // i ∈ S} ℂ)
    (hres : (1 + G₀ * embedBlock S D_S) * G = G₀) :
    (1 + G₀ * embedBlock S D_S)⁻¹ = 1 - G * embedBlock S D_S :=
  Replay.woodbury_resolvent_inv G₀ G (embedBlock S D_S) hres

/-! ### 1B. Operator-Norm Subblock Bounds & Unconditional Matrix Inverse Perturbation -/

lemma opNormLe_inclMat (S : Finset Ω) : Traces.OpNormLe (inclMat S) 1 := by
  rw [Traces.opNormLe_iff_sq _ zero_le_one]
  intro v
  simp only [one_pow, one_mul, Traces.vecNormSq]
  have hmul : ∀ i : Ω, ((inclMat S) *ᵥ v) i = if hi : i ∈ S then v ⟨i, hi⟩ else 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, inclMat]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro j _ hj
        have hne : i ≠ j.1 := fun h => hj (Subtype.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : i ≠ j.1 := fun h => hi (h ▸ j.2)
      simp [hne]
  simp_rw [hmul]
  have hsplit : ∑ i : Ω, ‖if hi : i ∈ S then v ⟨i, hi⟩ else 0‖ ^ 2 =
      ∑ i ∈ S, ‖if hi : i ∈ S then v ⟨i, hi⟩ else 0‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    simp [hi]
  rw [hsplit, ← Finset.sum_attach S]
  refine le_of_eq (Finset.sum_bij (fun (i : {x // x ∈ S}) _ => i)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => h)
    (fun j _ => ⟨j, Finset.mem_attach _ _, rfl⟩) (fun i _ => by simp [i.2]))

lemma opNormLe_inclMat_transpose (S : Finset Ω) : Traces.OpNormLe (inclMat S)ᵀ 1 := by
  have hct : (inclMat S)ᴴ = (inclMat S)ᵀ := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, inclMat]
    split_ifs <;> simp
  rw [← hct]
  exact Traces.opNormLe_conjTranspose (opNormLe_inclMat S)

lemma opNormLe_colsSub {G : Matrix Ω Ω ℂ} {C : ℝ} (hG : Traces.OpNormLe G C) (S : Finset Ω) :
    Traces.OpNormLe (colsSub G S) C := by
  rw [← mul_inclMat_eq_colsSub]
  simpa using Traces.opNormLe_mul hG (opNormLe_inclMat S)

lemma opNormLe_rowsSub {G : Matrix Ω Ω ℂ} {C : ℝ} (hG : Traces.OpNormLe G C) (S : Finset Ω) :
    Traces.OpNormLe (rowsSub G S) C := by
  rw [← inclMat_transpose_mul_eq_rowsSub]
  simpa using Traces.opNormLe_mul (opNormLe_inclMat_transpose S) hG

lemma opNormLe_submat {G : Matrix Ω Ω ℂ} {C : ℝ} (hG : Traces.OpNormLe G C) (S : Finset Ω) :
    Traces.OpNormLe (Traces.submat G S S) C := by
  rw [← rowsSub_mul_colsSub_eq G S]
  simpa using Traces.opNormLe_mul (opNormLe_inclMat_transpose S)
    (Traces.opNormLe_mul hG (opNormLe_inclMat S))

/-- Unconditional matrix inverse perturbation theorem:
if `M * M_inv = 1`, `‖M_inv‖ ≤ K`, `‖M' - M‖ ≤ ε`, and `K * ε < 1`, then `M'` is automatically
invertible with explicit inverse `M'_inv` satisfying `‖M'_inv‖ ≤ K / (1 - K ε)` and
`‖M'_inv - M_inv‖ ≤ K² ε / (1 - K ε)`. -/
theorem matrix_inv_perturbation {n : Type*} [Fintype n] [DecidableEq n]
    (M M_inv M' : Matrix n n ℂ) {K ε : ℝ} (hM : M * M_inv = 1)
    (hK : Traces.OpNormLe M_inv K) (hε : Traces.OpNormLe (M' - M) ε) (hsmall : K * ε < 1) :
    ∃ M'_inv : Matrix n n ℂ, M' * M'_inv = 1 ∧ M'_inv * M' = 1 ∧
      Traces.OpNormLe M'_inv (K / (1 - K * ε)) ∧
      Traces.OpNormLe (M'_inv - M_inv) (K ^ 2 * ε / (1 - K * ε)) := by
  have hM_left : M_inv * M = 1 := Replay.matrix_mul_eq_one_comm M M_inv hM
  have h1sub_pos : 0 < 1 - K * ε := sub_pos.mpr hsmall
  have hneg_norm : ∀ u : n → ℂ, Traces.vecNorm (-u) = Traces.vecNorm u := fun u => by
    simpa using Traces.vecNorm_smul (-1 : ℂ) u
  have hinj : Function.Injective (Matrix.toLin' M') := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hMv : M *ᵥ v = -((M' - M) *ᵥ v) :=
      eq_neg_of_add_eq_zero_left (by rw [← Matrix.add_mulVec, add_sub_cancel]; exact hv)
    have hv_eq : v = -(M_inv *ᵥ ((M' - M) *ᵥ v)) := by
      calc v = (M_inv * M) *ᵥ v := by rw [hM_left, Matrix.one_mulVec]
        _ = M_inv *ᵥ (-((M' - M) *ᵥ v)) := by rw [← Matrix.mulVec_mulVec, hMv]
        _ = -(M_inv *ᵥ ((M' - M) *ᵥ v)) := by
            have h := Matrix.mulVec_smul M_inv (-1 : ℂ) ((M' - M) *ᵥ v)
            simp only [neg_one_smul] at h; exact h
    have hnorm : Traces.vecNorm v ≤ K * ε * Traces.vecNorm v := by
      calc Traces.vecNorm v = Traces.vecNorm (M_inv *ᵥ ((M' - M) *ᵥ v)) := by
            conv_lhs => rw [hv_eq]
            exact hneg_norm _
        _ ≤ K * (ε * Traces.vecNorm v) := (hK.2 _).trans (mul_le_mul_of_nonneg_left (hε.2 v) hK.1)
        _ = K * ε * Traces.vecNorm v := by ring
    have hv0 : Traces.vecNorm v = 0 := by nlinarith [Traces.vecNorm_nonneg v]
    exact (Replay.vecNormSq_eq_zero_iff v).mp (by
      change Traces.vecNormSq v = 0; rw [← Traces.vecNorm_sq, hv0, zero_pow two_ne_zero])
  let e : (n → ℂ) ≃ₗ[ℂ] (n → ℂ) := LinearEquiv.ofInjectiveEndo (Matrix.toLin' M') hinj
  let M'_inv : Matrix n n ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hright : M' * M'_inv = 1 := by
    apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_one]; apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, M'_inv, Matrix.toLin'_toMatrix']; exact e.apply_symm_apply v
  have hleft : M'_inv * M' = 1 := Replay.matrix_mul_eq_one_comm M' M'_inv hright
  have hnorm_inv : Traces.OpNormLe M'_inv (K / (1 - K * ε)) := by
    refine ⟨div_nonneg hK.1 h1sub_pos.le, fun v => ?_⟩
    let u : n → ℂ := M'_inv *ᵥ v
    have huv : M' *ᵥ u = v := by dsimp only [u]; rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]
    have hMu : M *ᵥ u = v - (M' - M) *ᵥ u :=
      eq_sub_of_add_eq (by rw [← Matrix.add_mulVec, add_sub_cancel]; exact huv)
    have hu_eq : u = M_inv *ᵥ v + (-(M_inv *ᵥ ((M' - M) *ᵥ u))) := by
      calc u = M_inv *ᵥ (v - (M' - M) *ᵥ u) := by rw [← hMu, Matrix.mulVec_mulVec, hM_left, Matrix.one_mulVec]
        _ = M_inv *ᵥ v + (-(M_inv *ᵥ ((M' - M) *ᵥ u))) := by rw [Matrix.mulVec_sub, sub_eq_add_neg]
    have htri : Traces.vecNorm u ≤ K * Traces.vecNorm v + K * ε * Traces.vecNorm u := by
      calc Traces.vecNorm u ≤ Traces.vecNorm (M_inv *ᵥ v) + Traces.vecNorm (-(M_inv *ᵥ ((M' - M) *ᵥ u))) := by
            conv_lhs => rw [hu_eq]
            exact Traces.vecNorm_add_le _ _
        _ = Traces.vecNorm (M_inv *ᵥ v) + Traces.vecNorm (M_inv *ᵥ ((M' - M) *ᵥ u)) := by rw [hneg_norm]
        _ ≤ K * Traces.vecNorm v + K * (ε * Traces.vecNorm u) :=
            add_le_add (hK.2 v) ((hK.2 _).trans (mul_le_mul_of_nonneg_left (hε.2 u) hK.1))
        _ = K * Traces.vecNorm v + K * ε * Traces.vecNorm u := by ring
    simpa [div_mul_eq_mul_div] using (le_div_iff₀' h1sub_pos).mpr (by linarith : (1 - K * ε) * Traces.vecNorm u ≤ K * Traces.vecNorm v)
  have hdiff_eq : M'_inv - M_inv = -(M_inv * (M' - M) * M'_inv) := by
    have h1 : M_inv * (M' - M) * M'_inv = M_inv - M'_inv := by
      calc M_inv * (M' - M) * M'_inv = M_inv * (M' * M'_inv) - (M_inv * M) * M'_inv := by
            simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = M_inv - M'_inv := by rw [hright, hM_left, Matrix.mul_one, Matrix.one_mul]
    rw [h1, neg_sub]
  have hdiff_norm : Traces.OpNormLe (M'_inv - M_inv) (K ^ 2 * ε / (1 - K * ε)) := by
    rw [hdiff_eq]
    have hprod := Traces.opNormLe_neg (Traces.opNormLe_mul (Traces.opNormLe_mul hK hε) hnorm_inv)
    rwa [show K * ε * (K / (1 - K * ε)) = K ^ 2 * ε / (1 - K * ε) by ring] at hprod
  exact ⟨M'_inv, hright, hleft, hnorm_inv, hdiff_norm⟩

/-- Factor-2 specialization when `K * ε ≤ 1/2`. -/
theorem matrix_inv_perturbation_half {n : Type*} [Fintype n] [DecidableEq n]
    (M M_inv M' : Matrix n n ℂ) {K ε : ℝ} (hM : M * M_inv = 1)
    (hK : Traces.OpNormLe M_inv K) (hε : Traces.OpNormLe (M' - M) ε) (hsmall : K * ε ≤ 1 / 2) :
    ∃ M'_inv : Matrix n n ℂ, M' * M'_inv = 1 ∧ M'_inv * M' = 1 ∧
      Traces.OpNormLe M'_inv (2 * K) ∧ Traces.OpNormLe (M'_inv - M_inv) (2 * K ^ 2 * ε) := by
  rcases matrix_inv_perturbation M M_inv M' hM hK hε (by linarith) with ⟨M'_inv, hr, hl, hnorm, hdiff⟩
  have hpos : (0 : ℝ) < 1 - K * ε := by linarith
  refine ⟨M'_inv, hr, hl, Traces.opNormLe_mono hnorm ((div_le_iff₀ hpos).mpr (by nlinarith [hK.1])),
    Traces.opNormLe_mono hdiff ((div_le_iff₀ hpos).mpr (by nlinarith [mul_nonneg (sq_nonneg K) hε.1]))⟩

/-- **Woodbury Local-to-Shadow Green Comparison**:
Given entering Green matrices `G₀, Ĝ₀` (`‖·‖ ≤ B_G`, `‖Ĝ₀ - G₀‖ ≤ δ_G`), diagonal edits
`D_S, D̂_S` (`‖·‖ ≤ B_D`, `‖D̂_S - D_S‖ ≤ δ_D`), and divisor bound `‖(1 + G₀_{SS} D_S)⁻¹‖ ≤ K`
with `K (B_G δ_D + δ_G B_D) ≤ 1/2`, the perturbed divisor exists with norm `≤ 2 K` and `Ĝ - G`
obeys an explicit operator-norm comparison bound (including at the prospective first crossing). -/
theorem woodbury_green_transfer_bound
    (G₀ G₀Hat G GHat : Matrix Ω Ω ℂ) (S : Finset Ω)
    (D_S D_SHat M_inv : Matrix {i // i ∈ S} {i // i ∈ S} ℂ) {B_G B_D δ_G δ_D K : ℝ}
    (hG₀ : Traces.OpNormLe G₀ B_G) (hG₀Hat : Traces.OpNormLe G₀Hat B_G)
    (hdG : Traces.OpNormLe (G₀Hat - G₀) δ_G) (hD : Traces.OpNormLe D_S B_D)
    (hDHat : Traces.OpNormLe D_SHat B_D) (hdD : Traces.OpNormLe (D_SHat - D_S) δ_D)
    (hres : (1 + G₀ * embedBlock S D_S) * G = G₀)
    (hresHat : (1 + G₀Hat * embedBlock S D_SHat) * GHat = G₀Hat)
    (hM : (1 + Traces.submat G₀ S S * D_S) * M_inv = 1) (hK : Traces.OpNormLe M_inv K)
    (hsmall : K * (B_G * δ_D + δ_G * B_D) ≤ 1 / 2) :
    ∃ MHat_inv : Matrix {i // i ∈ S} {i // i ∈ S} ℂ,
      (1 + Traces.submat G₀Hat S S * D_SHat) * MHat_inv = 1 ∧
      Traces.OpNormLe MHat_inv (2 * K) ∧
      Traces.OpNormLe (GHat - G)
        (δ_G + 2 * K * B_G * (B_G * δ_D + 2 * δ_G * B_D) +
          2 * K ^ 2 * B_G ^ 2 * B_D * (B_G * δ_D + δ_G * B_D)) := by
  let M := (1 : Matrix {i // i ∈ S} {i // i ∈ S} ℂ) + Traces.submat G₀ S S * D_S
  let MHat := (1 : Matrix {i // i ∈ S} {i // i ∈ S} ℂ) + Traces.submat G₀Hat S S * D_SHat
  have hMdiff_eq : MHat - M =
      Traces.submat G₀Hat S S * (D_SHat - D_S) + Traces.submat (G₀Hat - G₀) S S * D_S := by
    ext i j; simp only [M, MHat, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Traces.submat,
      ← Finset.sum_add_distrib]
    rw [show (1 : Matrix {i // i ∈ S} {i // i ∈ S} ℂ) i j + ∑ k, G₀Hat i.1 k.1 * D_SHat k j -
        ((1 : Matrix {i // i ∈ S} {i // i ∈ S} ℂ) i j + ∑ k, G₀ i.1 k.1 * D_S k j) =
        ∑ k, (G₀Hat i.1 k.1 * D_SHat k j - G₀ i.1 k.1 * D_S k j) by rw [Finset.sum_sub_distrib]; ring]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hMdiff : Traces.OpNormLe (MHat - M) (B_G * δ_D + δ_G * B_D) := by
    rw [hMdiff_eq]; exact Traces.opNormLe_add
      (Traces.opNormLe_mul (opNormLe_submat hG₀Hat S) hdD) (Traces.opNormLe_mul (opNormLe_submat hdG S) hD)
  rcases matrix_inv_perturbation_half M M_inv MHat hM hK hMdiff hsmall with
    ⟨MHat_inv, hMHat_r, _, hMHat_norm, hMHat_diff⟩
  refine ⟨MHat_inv, hMHat_r, hMHat_norm, ?_⟩
  let A₁ := colsSub G₀Hat S; let A₀ := colsSub G₀ S
  let R₁ := rowsSub G₀Hat S; let R₀ := rowsSub G₀ S
  have htel : GHat - G = (G₀Hat - G₀) -
      ((A₁ - A₀) * D_SHat * MHat_inv * R₁ + A₀ * (D_SHat - D_S) * MHat_inv * R₁ +
       A₀ * D_S * (MHat_inv - M_inv) * R₁ + A₀ * D_S * M_inv * (R₁ - R₀)) := by
    rw [woodbury_subblock_resolvent G₀Hat GHat S D_SHat MHat_inv hresHat hMHat_r,
      woodbury_subblock_resolvent G₀ G S D_S M_inv hres hM]
    change (G₀Hat - A₁ * D_SHat * MHat_inv * R₁) - (G₀ - A₀ * D_S * M_inv * R₀) = _
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have hA : Traces.OpNormLe (A₁ - A₀) δ_G := opNormLe_colsSub hdG S
  have hR : Traces.OpNormLe (R₁ - R₀) δ_G := opNormLe_rowsSub hdG S
  have hsum4 := Traces.opNormLe_add (Traces.opNormLe_add (Traces.opNormLe_add
    (Traces.opNormLe_mul (Traces.opNormLe_mul (Traces.opNormLe_mul hA hDHat) hMHat_norm) (opNormLe_rowsSub hG₀Hat S))
    (Traces.opNormLe_mul (Traces.opNormLe_mul (Traces.opNormLe_mul (opNormLe_colsSub hG₀ S) hdD) hMHat_norm) (opNormLe_rowsSub hG₀Hat S)))
    (Traces.opNormLe_mul (Traces.opNormLe_mul (Traces.opNormLe_mul (opNormLe_colsSub hG₀ S) hD) hMHat_diff) (opNormLe_rowsSub hG₀Hat S)))
    (Traces.opNormLe_mul (Traces.opNormLe_mul (Traces.opNormLe_mul (opNormLe_colsSub hG₀ S) hD) hK) hR)
  have hfull := Traces.opNormLe_sub hdG hsum4
  rw [← htel] at hfull
  refine Traces.opNormLe_mono hfull ?_
  have hnn : 0 ≤ K * B_G * B_D * δ_G := mul_nonneg (mul_nonneg (mul_nonneg hK.1 hG₀.1) hD.1) hdG.1
  linarith

end WoodburySubblock

end ShadowTransfer

/-!
================================================================================
## Section 2: First-Crossing Stopping Rules & Forward/Reverse Equivalence
================================================================================
-/

section FirstCrossingEquivalence

/-- First index `k ≤ N` where predicate `P k` fails, or `N + 1` if `P` holds on all `0 .. N`. -/
def firstFailureTime (P : ℕ → Prop) (N : ℕ) : ℕ :=
  open Classical in
  Nat.find (⟨N + 1, Or.inl rfl⟩ : ∃ k, k = N + 1 ∨ ¬ P k)

lemma firstFailureTime_le_succ (P : ℕ → Prop) (N : ℕ) :
    firstFailureTime P N ≤ N + 1 := by
  classical
  unfold firstFailureTime
  exact Nat.find_min' (⟨N + 1, Or.inl rfl⟩ : ∃ k, k = N + 1 ∨ ¬ P k) (Or.inl rfl)

lemma lt_firstFailureTime_iff (P : ℕ → Prop) (N k : ℕ) (hk : k ≤ N) :
    k < firstFailureTime P N ↔ ∀ j ≤ k, P j := by
  classical
  unfold firstFailureTime
  rw [Nat.lt_find_iff]
  constructor
  · intro h j hj
    have hnot := h j hj
    push Not at hnot
    exact hnot.2
  · intro h j hj
    push Not
    exact ⟨by omega, h j hj⟩

lemma firstFailureTime_eq_succ_iff (P : ℕ → Prop) (N : ℕ) :
    firstFailureTime P N = N + 1 ↔ ∀ k ≤ N, P k := by
  have hle := firstFailureTime_le_succ P N
  constructor
  · intro h k hk
    have hlt : k < firstFailureTime P N := by omega
    exact (lt_firstFailureTime_iff P N k hk).mp hlt k le_rfl
  · intro h
    by_contra hne
    have hlt : firstFailureTime P N ≤ N := by omega
    have hgt : N < firstFailureTime P N := (lt_firstFailureTime_iff P N N le_rfl).mpr h
    omega

lemma firstFailureTime_le_N_iff (P : ℕ → Prop) (N : ℕ) :
    firstFailureTime P N ≤ N ↔ ∃ k ≤ N, ¬ P k := by
  have hle := firstFailureTime_le_succ P N
  constructor
  · intro h
    by_contra hall
    push Not at hall
    have heq := (firstFailureTime_eq_succ_iff P N).mpr hall
    omega
  · rintro ⟨k, hk, hnp⟩
    classical
    unfold firstFailureTime
    exact (Nat.find_min' (⟨N + 1, Or.inl rfl⟩ : ∃ j, j = N + 1 ∨ ¬ P j) (Or.inr hnp)).trans hk

lemma not_P_at_firstFailureTime (P : ℕ → Prop) (N : ℕ) (h : firstFailureTime P N ≤ N) :
    ¬ P (firstFailureTime P N) := by
  classical
  unfold firstFailureTime at h ⊢
  have hspec := Nat.find_spec (⟨N + 1, Or.inl rfl⟩ : ∃ j, j = N + 1 ∨ ¬ P j)
  rcases hspec with heq | hnp
  · omega
  · exact hnp

lemma P_before_firstFailureTime (P : ℕ → Prop) (N j : ℕ) (hj : j < firstFailureTime P N) :
    P j := by
  have hjN : j ≤ N := by
    have := firstFailureTime_le_succ P N
    omega
  exact (lt_firstFailureTime_iff P N j hjN).mp hj j le_rfl

/-- **Forward Deterministic Soundness (actual algorithm direction)**:
If the entry state is globally legal, local tests transfer to outer exact bounds at any step
whose strict prefix is globally legal (including the prospective crossing step), and outer bounds
imply global legality, then:
1. Local acceptance on `0 .. N` implies global legality on `0 .. N`.
2. `firstFailureTime LocalOk N ≤ firstFailureTime Legal N` (no first global violation occurs
   before a local alarm!). -/
theorem forward_sweep_no_first_global_violation
    (Legal LocalOk OuterOk : ℕ → Prop) (N : ℕ)
    (h_transfer_fwd : ∀ k ≤ N, (∀ j < k, Legal j) → LocalOk k → OuterOk k)
    (h_global_imp : ∀ k ≤ N, (∀ j < k, Legal j) → OuterOk k → Legal k) :
    (∀ m ≤ N, (∀ k ≤ m, LocalOk k) → ∀ k ≤ m, Legal k) ∧
      firstFailureTime LocalOk N ≤ firstFailureTime Legal N := by
  have hprefix : ∀ m ≤ N, (∀ k ≤ m, LocalOk k) → ∀ k ≤ m, Legal k := by
    intro m hm hloc k hk
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have hkN : k ≤ N := hk.trans hm
      have hprev : ∀ j < k, Legal j := fun j hj => ih j hj (hj.le.trans hk)
      exact h_global_imp k hkN hprev (h_transfer_fwd k hkN hprev (hloc k hk))
  refine ⟨hprefix, ?_⟩
  by_contra hlt
  push Not at hlt
  have hleg_le : firstFailureTime Legal N ≤ N := by
    have := firstFailureTime_le_succ LocalOk N
    omega
  have hloc_all : ∀ k ≤ firstFailureTime Legal N, LocalOk k := fun k hk =>
    P_before_firstFailureTime LocalOk N k (lt_of_le_of_lt hk hlt)
  have hleg_at := hprefix (firstFailureTime Legal N) hleg_le hloc_all
    (firstFailureTime Legal N) le_rfl
  exact not_P_at_firstFailureTime Legal N hleg_le hleg_at

/-- **Reverse First-Crossing Implication (probability direction)**:
If exact inner bounds transfer to local acceptance AND outer bounds at any step whose strict
prefix is globally legal, and outer bounds imply global legality, then:
1. Exact inner bounds on `0 .. m` imply BOTH local acceptance and global legality on `0 .. m`.
2. `firstFailureTime InnerOk N ≤ firstFailureTime LocalOk N` and
   `firstFailureTime InnerOk N ≤ firstFailureTime Legal N`. -/
theorem reverse_sweep_inner_implies_local_and_legal
    (Legal InnerOk LocalOk OuterOk : ℕ → Prop) (N : ℕ)
    (h_transfer_rev : ∀ k ≤ N, (∀ j < k, Legal j) → InnerOk k → LocalOk k ∧ OuterOk k)
    (h_global_imp : ∀ k ≤ N, (∀ j < k, Legal j) → OuterOk k → Legal k) :
    (∀ m ≤ N, (∀ k ≤ m, InnerOk k) → ∀ k ≤ m, LocalOk k ∧ Legal k) ∧
      firstFailureTime InnerOk N ≤ firstFailureTime LocalOk N ∧
      firstFailureTime InnerOk N ≤ firstFailureTime Legal N := by
  have hprefix : ∀ m ≤ N, (∀ k ≤ m, InnerOk k) → ∀ k ≤ m, LocalOk k ∧ Legal k := by
    intro m hm hin k hk
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have hkN : k ≤ N := hk.trans hm
      have hprev : ∀ j < k, Legal j := fun j hj => (ih j hj (hj.le.trans hk)).2
      have ⟨hloc, hout⟩ := h_transfer_rev k hkN hprev (hin k hk)
      exact ⟨hloc, h_global_imp k hkN hprev hout⟩
  refine ⟨hprefix, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hloc_le : firstFailureTime LocalOk N ≤ N := by
      have := firstFailureTime_le_succ InnerOk N
      omega
    have hin_all : ∀ k ≤ firstFailureTime LocalOk N, InnerOk k := fun k hk =>
      P_before_firstFailureTime InnerOk N k (lt_of_le_of_lt hk hlt)
    have hloc_at := (hprefix (firstFailureTime LocalOk N) hloc_le hin_all
      (firstFailureTime LocalOk N) le_rfl).1
    exact not_P_at_firstFailureTime LocalOk N hloc_le hloc_at
  · by_contra hlt
    push Not at hlt
    have hleg_le : firstFailureTime Legal N ≤ N := by
      have := firstFailureTime_le_succ InnerOk N
      omega
    have hin_all : ∀ k ≤ firstFailureTime Legal N, InnerOk k := fun k hk =>
      P_before_firstFailureTime InnerOk N k (lt_of_le_of_lt hk hlt)
    have hleg_at := (hprefix (firstFailureTime Legal N) hleg_le hin_all
      (firstFailureTime Legal N) le_rfl).2
    exact not_P_at_firstFailureTime Legal N hleg_le hleg_at

/-- **Master Forward/Reverse First-Crossing Equivalence**:
Under two-way local-to-shadow transfer through the prospective crossing step,
`τ_inner ≤ τ_local ≤ τ_global`, every local alarm implies an exact inner alarm at a step whose
strict prefix is globally legal, and every locally accepted trajectory is globally legal everywhere. -/
theorem first_crossing_forward_reverse_equivalence
    (Legal InnerOk LocalOk OuterOk : ℕ → Prop) (N : ℕ)
    (h_transfer_fwd : ∀ k ≤ N, (∀ j < k, Legal j) → LocalOk k → OuterOk k)
    (h_transfer_rev : ∀ k ≤ N, (∀ j < k, Legal j) → InnerOk k → LocalOk k ∧ OuterOk k)
    (h_global_imp : ∀ k ≤ N, (∀ j < k, Legal j) → OuterOk k → Legal k) :
    firstFailureTime InnerOk N ≤ firstFailureTime LocalOk N ∧
      firstFailureTime LocalOk N ≤ firstFailureTime Legal N ∧
      ((∀ k ≤ N, LocalOk k) → ∀ k ≤ N, Legal k) ∧
      ((∃ k ≤ N, ¬ LocalOk k) → ∃ k ≤ N, (∀ j < k, Legal j) ∧ ¬ InnerOk k) := by
  have hfwd := forward_sweep_no_first_global_violation Legal LocalOk OuterOk N
    h_transfer_fwd h_global_imp
  have hrev := reverse_sweep_inner_implies_local_and_legal Legal InnerOk LocalOk OuterOk N
    h_transfer_rev h_global_imp
  refine ⟨hrev.2.1, hfwd.2, fun hloc => hfwd.1 N le_rfl hloc, ?_⟩
  intro hfail
  have hloc_le : firstFailureTime LocalOk N ≤ N := (firstFailureTime_le_N_iff LocalOk N).mpr hfail
  have hin_le : firstFailureTime InnerOk N ≤ N := hrev.2.1.trans hloc_le
  refine ⟨firstFailureTime InnerOk N, hin_le, ?_, not_P_at_firstFailureTime InnerOk N hin_le⟩
  intro j hj
  have hj_leg : j < firstFailureTime Legal N := lt_of_lt_of_le hj hrev.2.2
  exact P_before_firstFailureTime Legal N j hj_leg

/-- **Probabilistic First-Crossing Comparison on `FiniteProductSpace`**:
The probability that the local algorithm fails on some prefix `k ≤ N` is bounded by the probability
that the exact shadow violates its inner threshold at some step `k ≤ N` whose ENTIRE strict prefix
`0 .. k - 1` is globally legal (with no conditioning on avoiding alarms!). -/
theorem prob_local_fail_le_exact_inner_fail
    {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
    {Val : Coord → Type*} [∀ i, Fintype (Val i)]
    (P : Replay.FiniteProductSpace Coord Val)
    (Legal InnerOk LocalOk OuterOk : ((i : Coord) → Val i) → ℕ → Prop) (N : ℕ)
    [DecidablePred (fun ω => ∃ k ≤ N, ¬ LocalOk ω k)]
    [DecidablePred (fun ω => ∃ k ≤ N, (∀ j < k, Legal ω j) ∧ ¬ InnerOk ω k)]
    (h_transfer_fwd : ∀ ω, ∀ k ≤ N, (∀ j < k, Legal ω j) → LocalOk ω k → OuterOk ω k)
    (h_transfer_rev : ∀ ω, ∀ k ≤ N, (∀ j < k, Legal ω j) → InnerOk ω k → LocalOk ω k ∧ OuterOk ω k)
    (h_global_imp : ∀ ω, ∀ k ≤ N, (∀ j < k, Legal ω j) → OuterOk ω k → Legal ω k) :
    P.eventProb (Finset.univ.filter (fun ω => ∃ k ≤ N, ¬ LocalOk ω k)) ≤
      P.eventProb (Finset.univ.filter (fun ω => ∃ k ≤ N, (∀ j < k, Legal ω j) ∧ ¬ InnerOk ω k)) := by
  refine P.eventProb_mono ?_
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact (first_crossing_forward_reverse_equivalence (Legal ω) (InnerOk ω) (LocalOk ω) (OuterOk ω) N
    (h_transfer_fwd ω) (h_transfer_rev ω) (h_global_imp ω)).2.2.2 hω

/-- **Concrete Threshold Transfer for the Records of a Tile**:
Instantiates the exact inner/local/outer margin table:
* Additive records (`lag, spatial, fourth, L, J`): inner `τ/4`, local `τ`, outer `2 τ` with
  comparison error `err ≤ τ/4`.
* Weighted defect `S_i`: inner `t^{r - d/2}`, local `(1/2) t^{r-d}`, outer `(3/5) t^{r-d}` with
  comparison error `err ≤ (1/10) t^{r-d}` and `t^{d/2} ≤ 2/5`.
* Woodbury divisor: inner `t^{-80}`, local `t^{-100}`, outer `2 t^{-100}` with `2 t^{-80} ≤ t^{-100}`
  and factor-2 perturbation transfer. -/
theorem concrete_sweep_threshold_transfer
    {x_ex x_loc τ err_add S_ex S_loc S_thr err_S t d div_ex div_loc : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hτ : 0 ≤ τ) (hSthr : 0 ≤ S_thr)
    (herr_add : err_add ≤ τ / 4) (hdiff_add : |x_ex - x_loc| ≤ err_add)
    (herr_S : err_S ≤ (1 / 10 : ℝ) * S_thr) (hdiff_S : |S_ex - S_loc| ≤ err_S)
    (htd : t ^ (d / 2) ≤ 2 / 5)
    (hdiv_gap : 2 * t ^ (-80 : ℝ) ≤ t ^ (-100 : ℝ))
    (hdiv_fwd : div_loc ≤ t ^ (-100 : ℝ) → div_ex ≤ 2 * div_loc)
    (hdiv_rev : div_ex ≤ t ^ (-80 : ℝ) → div_loc ≤ 2 * div_ex) :
    -- Forward (local → outer):
    ((x_loc ≤ τ ∧ S_loc ≤ (1 / 2) * S_thr ∧ div_loc ≤ t ^ (-100 : ℝ)) →
      x_ex ≤ 2 * τ ∧ S_ex ≤ (3 / 5) * S_thr ∧ div_ex ≤ 2 * t ^ (-100 : ℝ)) ∧
    -- Reverse (inner → local ∧ outer):
    ((x_ex ≤ τ / 4 ∧ S_ex ≤ t ^ (d / 2) * S_thr ∧ div_ex ≤ t ^ (-80 : ℝ)) →
      (x_loc ≤ τ ∧ S_loc ≤ (1 / 2) * S_thr ∧ div_loc ≤ t ^ (-100 : ℝ)) ∧
      (x_ex ≤ 2 * τ ∧ S_ex ≤ (3 / 5) * S_thr ∧ div_ex ≤ 2 * t ^ (-100 : ℝ))) := by
  have _ := ht0; have _ := ht1
  have habs_add := abs_sub_le_iff.mp hdiff_add
  have habs_S := abs_sub_le_iff.mp hdiff_S
  refine ⟨?_, ?_⟩
  · rintro ⟨hxl, hSl, hdl⟩
    refine ⟨by linarith, by linarith, (hdiv_fwd hdl).trans (by linarith)⟩
  · rintro ⟨hxe, hSe, hde⟩
    have hS_in_le : S_ex ≤ (2 / 5) * S_thr := hSe.trans (mul_le_mul_of_nonneg_right htd hSthr)
    have hdl : div_loc ≤ t ^ (-100 : ℝ) := (hdiv_rev hde).trans (by linarith)
    have hde_out : div_ex ≤ 2 * t ^ (-100 : ℝ) := by
      have hpos : 0 ≤ t ^ (-80 : ℝ) := Real.rpow_nonneg ht0.le _
      linarith
    exact ⟨⟨by linarith, by linarith, hdl⟩, ⟨by linarith, by linarith, hde_out⟩⟩

end FirstCrossingEquivalence

/-!
================================================================================
## Section 3: Exact Rollback Determinism, Unread Independence & Finite Auxiliary Search

================================================================================
-/

section RollbackAndAuxSearch

/-- Hard-pending mask update on trial rollback:
marks every active site in the tile and its `3 B R` enlargement `tileEnlarged` as hard pending,
preserving all previously pending sites. -/
def rollbackPending {Site : Type*} [DecidableEq Site]
    (hardPending active tileEnlarged : Finset Site) : Finset Site :=
  hardPending ∪ (tileEnlarged ∩ active)

/-- Exact rollback invariants: reverting a failed trial leaves the pre-trial numerical data,
active set, and accepted terminals untouched (undoing any preconversions!), preserves existing
hard-pending sites, adds every active site in `tileEnlarged` to the hard-pending mask, and
keeps newly added hard-pending sites disjoint from accepted terminals. -/
theorem rollback_state_invariants {Site : Type*} [DecidableEq Site]
    (active terminals hardPending tileEnlarged : Finset Site)
    (hdisj : Disjoint active terminals) :
    hardPending ⊆ rollbackPending hardPending active tileEnlarged ∧
      (∀ x ∈ tileEnlarged, x ∈ active → x ∈ rollbackPending hardPending active tileEnlarged) ∧
      Disjoint (tileEnlarged ∩ active) terminals := by
  refine ⟨Finset.subset_union_left, ?_, Disjoint.mono_left Finset.inter_subset_right hdisj⟩
  intro x hx hact
  exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hact⟩)

/-- Post-processing an `AdaptiveTree` with a purely local deterministic function (such as rollback
followed by deterministic finite auxiliary search) reads no additional coordinates. -/
def mapAdaptiveTree {Coord : Type*} {Val : Coord → Type*} {Out₁ Out₂ : Type*}
    (f : Out₁ → Out₂) :
    Replay.AdaptiveTree Coord Val Out₁ → Replay.AdaptiveTree Coord Val Out₂
  | .leaf out => .leaf (f out)
  | .query c next => .query c (fun v => mapAdaptiveTree f (next v))

theorem mapAdaptiveTree_eval {Coord : Type*} {Val : Coord → Type*} {Out₁ Out₂ : Type*}
    (f : Out₁ → Out₂) (t : Replay.AdaptiveTree Coord Val Out₁) (ω : (i : Coord) → Val i) :
    Replay.AdaptiveTree.eval (mapAdaptiveTree f t) ω = f (Replay.AdaptiveTree.eval t ω) := by
  induction t with
  | leaf out => rfl
  | query c next ih => exact ih (ω c)

theorem mapAdaptiveTree_readCoords {Coord : Type*} [DecidableEq Coord]
    {Val : Coord → Type*} {Out₁ Out₂ : Type*}
    (f : Out₁ → Out₂) (t : Replay.AdaptiveTree Coord Val Out₁) (ω : (i : Coord) → Val i) :
    Replay.AdaptiveTree.readCoords (mapAdaptiveTree f t) ω =
      Replay.AdaptiveTree.readCoords t ω := by
  induction t with
  | leaf _ => rfl
  | query c next ih =>
    simp only [mapAdaptiveTree, Replay.AdaptiveTree.readCoords, ih (ω c)]

theorem mapAdaptiveTree_transcript {Coord : Type*} [DecidableEq Coord]
    {Val : Coord → Type*} {Out₁ Out₂ : Type*}
    (f : Out₁ → Out₂) (t : Replay.AdaptiveTree Coord Val Out₁) (ω : (i : Coord) → Val i) :
    Replay.AdaptiveTree.transcript (mapAdaptiveTree f t) ω =
      Replay.AdaptiveTree.transcript t ω := by
  induction t with
  | leaf _ => rfl
  | query c next ih =>
    simp only [mapAdaptiveTree, Replay.AdaptiveTree.transcript, ih (ω c)]

/-- **Exact Rollback & Unread-Coordinate Independence Theorem**:
Attaching a deterministic rollback + local all-auxiliary retry `post : Out₁ → Out₂` to an adaptive
trial `t` preserves the exact branch transcript and read-coordinate cylinder, so EVERY future event
`E` depending only on coordinates outside `readCoords t ω₀` remains strictly independent of the
trial transcript and rollback outcome! -/
theorem rollback_unread_coordinates_independent
    {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
    {Val : Coord → Type*} [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)]
    {Out₁ Out₂ : Type*}
    (P : Replay.FiniteProductSpace Coord Val)
    (t : Replay.AdaptiveTree Coord Val Out₁) (post : Out₁ → Out₂)
    (ω₀ : (i : Coord) → Val i)
    (E : Finset ((i : Coord) → Val i))
    (hunread : ∀ ω₁ ω₂,
      (∀ i, i ∉ Replay.AdaptiveTree.readCoords t ω₀ → ω₁ i = ω₂ i) →
      (ω₁ ∈ E ↔ ω₂ ∈ E)) :
    let t' := mapAdaptiveTree post t
    let B := Finset.univ.filter
      (fun ω => Replay.AdaptiveTree.transcript t' ω = Replay.AdaptiveTree.transcript t' ω₀)
    B = Replay.FiniteProductSpace.cylinder (Replay.AdaptiveTree.readCoords t ω₀) ω₀ ∧
      P.eventProb (B ∩ E) = P.eventProb B * P.eventProb E := by
  intro t' B
  have hB : B = Replay.FiniteProductSpace.cylinder (Replay.AdaptiveTree.readCoords t ω₀) ω₀ := by
    have h1 := Replay.AdaptiveTree.transcript_event_eq_cylinder t' ω₀
    rw [mapAdaptiveTree_readCoords post t ω₀] at h1
    exact h1
  refine ⟨hB, ?_⟩
  rw [hB]
  exact P.eventProb_cylinder_inter_unread (Replay.AdaptiveTree.readCoords t ω₀) ω₀ E hunread

/-- **Deterministic Finite Auxiliary Search Existence on `FiniteProductSpace`**:
If an auxiliary trial on a finite product space fails with probability strictly less than `1`,
then at least one admissible auxiliary seed exists deterministically (with positive weight). -/
theorem exists_admissible_aux_seed_of_fail_prob_lt_one
    {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
    {Val : Coord → Type*} [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)]
    (P : Replay.FiniteProductSpace Coord Val)
    (Fail : Finset ((i : Coord) → Val i))
    (hfail : P.eventProb Fail < 1) :
    ∃ ω : (i : Coord) → Val i, ω ∉ Fail ∧ 0 < P.prob ω := by
  by_contra hnone
  push Not at hnone
  have hcompl_zero : ∑ ω ∈ Failᶜ, P.prob ω = 0 := by
    refine Finset.sum_eq_zero fun ω hω => ?_
    have hnot : ω ∉ Fail := Finset.mem_compl.mp hω
    exact le_antisymm (hnone ω hnot) (P.prob_nonneg ω)
  have htot : P.eventProb Fail + ∑ ω ∈ Failᶜ, P.prob ω = 1 := by
    unfold Replay.FiniteProductSpace.eventProb
    rw [Finset.sum_add_sum_compl, P.sum_prob_eq_one]
  linarith

/-- Lexicographically first admissible auxiliary seed in any finite linearly ordered seed space.
-/
def firstAdmissibleAuxSeed {Aux : Type*} [Fintype Aux] [LinearOrder Aux]
    (Accept : Aux → Prop) [DecidablePred Accept]
    (hex : ∃ s : Aux, Accept s) : Aux :=
  (Finset.univ.filter Accept).min' (by
    rcases hex with ⟨s, hs⟩
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩)

/-- Exact specification of `firstAdmissibleAuxSeed`: it is accepted, minimal among all accepted
seeds, and uniquely characterized by this property. -/
theorem firstAdmissibleAuxSeed_spec {Aux : Type*} [Fintype Aux] [LinearOrder Aux]
    (Accept : Aux → Prop) [DecidablePred Accept]
    (hex : ∃ s : Aux, Accept s) :
    let sStar := firstAdmissibleAuxSeed Accept hex
    Accept sStar ∧ (∀ s : Aux, Accept s → sStar ≤ s) ∧
      ∀ s' : Aux, Accept s' → (∀ s : Aux, Accept s → s' ≤ s) → s' = sStar := by
  intro sStar
  have hne : (Finset.univ.filter Accept).Nonempty := by
    rcases hex with ⟨s, hs⟩
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  have hmem : sStar ∈ Finset.univ.filter Accept := Finset.min'_mem _ hne
  have hacc : Accept sStar := (Finset.mem_filter.mp hmem).2
  have hmin : ∀ s : Aux, Accept s → sStar ≤ s := fun s hs =>
    Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
  refine ⟨hacc, hmin, fun s' hs' hmin' => le_antisymm (hmin' sStar hacc) (hmin s' hs')⟩

/-- **Deterministic Lexicographic Auxiliary Search on Finite Product Spaces**:
Given a finite product space of auxiliary coordinates `Fin k → Fin m` (encoding finite permutations
and auxiliary signs) with a product probability law under which failure has probability `< 1`,
there exists a UNIQUE lexicographically-first admissible auxiliary seed `sStar`, selected purely
deterministically without reading any future physical coordinates! -/
theorem exists_unique_lex_first_aux_seed {k : ℕ} {Val : Fin k → Type*}
    [∀ i, Fintype (Val i)] [∀ i, LinearOrder (Val i)]
    (P : Replay.FiniteProductSpace (Fin k) Val)
    (Fail : Finset ((i : Fin k) → Val i))
    (hfail : P.eventProb Fail < 1) :
    ∃! sStar : Lex ((i : Fin k) → Val i),
      ofLex sStar ∉ Fail ∧ ∀ s : Lex ((i : Fin k) → Val i), ofLex s ∉ Fail → sStar ≤ s := by
  rcases exists_admissible_aux_seed_of_fail_prob_lt_one P Fail hfail with ⟨ω, hω, _⟩
  let Accept : Lex ((i : Fin k) → Val i) → Prop := fun s => ofLex s ∉ Fail
  have hex : ∃ s, Accept s := ⟨toLex ω, hω⟩
  let sStar := firstAdmissibleAuxSeed Accept hex
  have hspec := firstAdmissibleAuxSeed_spec Accept hex
  exact ⟨sStar, ⟨hspec.1, hspec.2.1⟩, fun s' ⟨h1, h2⟩ => hspec.2.2 s' h1 h2⟩

/-- **Stretched-Exponential Sweep Layer Failure Bound**:
Combines `Replay.FiniteProductSpace.dag_simultaneous_failure_bound` with
`Replay.stretched_exp_absorption`: when the DAG input cell bound satisfies
`1 + ∑_{w → v} T_w ≤ exp(C_w (1 + log(1/t))³)` and per-cylinder failure probability is at most
`exp(-c t^{-γ})`, simultaneous failure over ALL energy cells at node `v` is at most
`exp(-c' t^{-γ})`. -/
theorem sweep_dag_stretched_exp_failure_bound
    {Coord V α : Type*} [Fintype Coord] [DecidableEq Coord] [DecidableEq V]
    {Val : Coord → Type*} [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)]
    (P : Replay.FiniteProductSpace Coord Val) (G : Replay.LayeredDAG V) (B : V → ℕ)
    (outCuts : ((i : Coord) → Val i) → V → Finset ℝ)
    (hstep : ∀ ω v,
      Replay.cellCount (outCuts ω v) ≤ B v * Replay.cellCount ((G.preds v).biUnion (outCuts ω)))
    (v : V) (A : Finset α) (C Fail : α → Finset ((i : Coord) → Val i))
    (TotalFail : Finset ((i : Coord) → Val i))
    {C_w c c' γ t : ℝ}
    (hCw : 0 ≤ C_w) (hcc' : c' < c) (hγ : 0 < γ) (ht0 : 0 < t)
    (ht_small : t ≤ Real.exp (-(C_w / ((c - c') * (min 1 (γ / 4)) ^ 4))))
    (hcells : (1 + ∑ w ∈ G.preds v, (Replay.treeBound G B w : ℝ)) ≤
      Real.exp (C_w * (1 + Replay.logClock t) ^ 3))
    (hcount : ∀ ω,
      (A.filter (fun a => ω ∈ C a)).card = Replay.cellCount ((G.preds v).biUnion (outCuts ω)))
    (hfail : ∀ a ∈ A, P.eventProb (Fail a) ≤ Real.exp (-c * t ^ (-γ)) * P.eventProb (C a))
    (hcover : TotalFail ⊆ A.biUnion Fail) :
    P.eventProb TotalFail ≤ Real.exp (-c' * t ^ (-γ)) := by
  have hpv : 0 ≤ Real.exp (-c * t ^ (-γ)) := (Real.exp_pos _).le
  have hdag := P.dag_simultaneous_failure_bound G B outCuts hstep v A C Fail TotalFail
    (Real.exp (-c * t ^ (-γ))) hpv hcount hfail hcover
  calc
    P.eventProb TotalFail
        ≤ Real.exp (-c * t ^ (-γ)) * (1 + ∑ w ∈ G.preds v, (Replay.treeBound G B w : ℝ)) := hdag
    _ ≤ Real.exp (-c * t ^ (-γ)) * Real.exp (C_w * (1 + Replay.logClock t) ^ 3) :=
        mul_le_mul_of_nonneg_left hcells hpv
    _ = Real.exp (C_w * (1 + Replay.logClock t) ^ 3) * Real.exp (-c * t ^ (-γ)) := mul_comm _ _
    _ ≤ Real.exp (-c' * t ^ (-γ)) :=
        Replay.stretched_exp_absorption hCw hcc' hγ ht0 ht_small

end RollbackAndAuxSearch

/-!
================================================================================
## Section 4: Grid-Cube Coloring, Bounded-Overlap Summation & Endpoint Rescaling

================================================================================
-/

section ColoringOverlapAndRescaling

/-! ### 4A. Periodic Torus Distance, `m³`-Coloring, Same-Color Separation & Bounded Overlap -/

section TorusColoring

/-- Cyclic 1D distance on `ZMod L`: `min((x - y).val, (y - x).val)`. -/
def torusCoordDist (L : ℕ) (x y : ZMod L) : ℕ :=
  min (x - y).val (y - x).val

/-- Periodic `ℓ∞` distance on `Torus3D L = Fin 3 → ZMod L`. -/
def torusLinfDist (L : ℕ) (x y : Torus3D L) : ℕ :=
  max (torusCoordDist L (x 0) (y 0))
    (max (torusCoordDist L (x 1) (y 1)) (torusCoordDist L (x 2) (y 2)))

lemma torusCoordDist_self (L : ℕ) (x : ZMod L) : torusCoordDist L x x = 0 := by
  simp [torusCoordDist]

lemma torusCoordDist_symm (L : ℕ) (x y : ZMod L) :
    torusCoordDist L x y = torusCoordDist L y x := by
  unfold torusCoordDist
  exact min_comm _ _

lemma zmod_val_sub_of_le {L : ℕ} [NeZero L] {a b : ZMod L} (h : b.val ≤ a.val) :
    (a - b).val = a.val - b.val := by
  have hlt : a.val - b.val < L := lt_of_le_of_lt (Nat.sub_le _ _) a.val_lt
  have heq : ((a.val - b.val : ℕ) : ZMod L) = a - b := by
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← heq, ZMod.val_natCast_of_lt hlt]

lemma zmod_val_neg_of_pos {L : ℕ} [NeZero L] {a : ZMod L} (h : 0 < a.val) :
    (-a).val = L - a.val := by
  have hlt : L - a.val < L := Nat.sub_lt (NeZero.pos L) h
  have hle : a.val ≤ L := a.val_lt.le
  have heq : ((L - a.val : ℕ) : ZMod L) = -a := by
    rw [Nat.cast_sub hle, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
  rw [← heq, ZMod.val_natCast_of_lt hlt]

lemma torusCoordDist_triangle {L : ℕ} [NeZero L] (x y z : ZMod L) :
    torusCoordDist L x z ≤ torusCoordDist L x y + torusCoordDist L y z := by
  have hadd : ∀ a b : ZMod L, (a + b).val ≤ a.val + b.val := fun a b => by
    rw [ZMod.val_add]; exact Nat.mod_le _ _
  have hdiff : ∀ a b : ZMod L, torusCoordDist L a b ≤ a.val + b.val := fun a b => by
    unfold torusCoordDist
    rcases le_total b.val a.val with h | h
    · exact (min_le_left _ _).trans (by rw [zmod_val_sub_of_le h]; omega)
    · exact (min_le_right _ _).trans (by rw [zmod_val_sub_of_le h]; omega)
  unfold torusCoordDist
  rcases le_total (x - y).val (y - x).val with h1 | h1 <;>
    rcases le_total (y - z).val (z - y).val with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
    have hxz : x - z = (x - y) + (y - z) := by ring
    exact (min_le_left _ _).trans (by rw [hxz]; exact hadd _ _)
  · rw [min_eq_left h1, min_eq_right h2]
    have hxz : x - z = (x - y) - (z - y) := by ring
    have hzx : z - x = (z - y) - (x - y) := by ring
    rcases le_total (z - y).val (x - y).val with h3 | h3
    · exact (min_le_left _ _).trans (by rw [hxz, zmod_val_sub_of_le h3]; omega)
    · exact (min_le_right _ _).trans (by rw [hzx, zmod_val_sub_of_le h3]; omega)
  · rw [min_eq_right h1, min_eq_left h2]
    have hxz : x - z = (y - z) - (y - x) := by ring
    have hzx : z - x = (y - x) - (y - z) := by ring
    rcases le_total (y - x).val (y - z).val with h3 | h3
    · exact (min_le_left _ _).trans (by rw [hxz, zmod_val_sub_of_le h3]; omega)
    · exact (min_le_right _ _).trans (by rw [hzx, zmod_val_sub_of_le h3]; omega)
  · rw [min_eq_right h1, min_eq_right h2]
    have hzx : z - x = (z - y) + (y - x) := by ring
    exact (min_le_right _ _).trans (by rw [hzx]; linarith [hadd (z - y) (y - x)])

lemma torusLinfDist_self (L : ℕ) (x : Torus3D L) : torusLinfDist L x x = 0 := by
  simp [torusLinfDist, torusCoordDist_self]

lemma torusLinfDist_symm (L : ℕ) (x y : Torus3D L) :
    torusLinfDist L x y = torusLinfDist L y x := by
  simp only [torusLinfDist, torusCoordDist_symm]

lemma torusLinfDist_triangle {L : ℕ} [NeZero L] (x y z : Torus3D L) :
    torusLinfDist L x z ≤ torusLinfDist L x y + torusLinfDist L y z := by
  unfold torusLinfDist
  have h0 := torusCoordDist_triangle (x 0) (y 0) (z 0)
  have h1 := torusCoordDist_triangle (x 1) (y 1) (z 1)
  have h2 := torusCoordDist_triangle (x 2) (y 2) (z 2)
  omega

lemma torusCoordDist_le_torusLinfDist (L : ℕ) (x y : Torus3D L) (d : Fin 3) :
    torusCoordDist L (x d) (y d) ≤ torusLinfDist L x y := by
  fin_cases d
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- 3D tile index of a site `x ∈ Torus3D (m * s * K)` for tile side `s`. -/
def tileIdx3D (m s K : ℕ) (x : Torus3D (m * s * K)) : Fin 3 → ℕ :=
  fun d => (x d).val / s

/-- Periodic `m³`-coloring of grid cubes on `Torus3D (m * s * K)`. -/
def tileColor3D (m s K : ℕ) (hm : 0 < m) (x : Torus3D (m * s * K)) : Fin 3 → Fin m :=
  fun d => ⟨((x d).val / s) % m, Nat.mod_lt _ hm⟩

/-- Exact 1D same-color tile separation: distinct same-color tiles of side `s` on `ZMod (m * s * K)`
have cyclic distance strictly greater than `(m - 1) * s`. -/
theorem same_color_1d_separated {m s K : ℕ} (hm : 2 ≤ m) (hs : 1 ≤ s) (hK : 1 ≤ K)
    (x y : ZMod (m * s * K))
    (hne : x.val / s ≠ y.val / s)
    (hcol : (x.val / s) % m = (y.val / s) % m) :
    (m - 1) * s < torusCoordDist (m * s * K) x y := by
  have hNe : NeZero (m * s * K) := ⟨by positivity⟩
  suffices hord : ∀ u v : ZMod (m * s * K),
      u.val / s < v.val / s → (u.val / s) % m = (v.val / s) % m →
      (m - 1) * s < torusCoordDist (m * s * K) u v by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hord x y hlt hcol
    · rw [torusCoordDist_symm]; exact hord y x hgt hcol.symm
  intro u v hlt hcm
  let a := u.val
  let b := v.val
  let qa := a / s
  let qb := b / s
  have hq_lt : qa < qb := hlt
  have hq_mod : qa % m = qb % m := hcm
  have haL : a < m * s * K := u.val_lt
  have hbL : b < m * s * K := v.val_lt
  have hL_eq : m * s * K = (m * K) * s := by ring
  have hqb_lt : qb < m * K := (Nat.div_lt_iff_lt_mul hs).mpr (by rw [← hL_eq]; exact hbL)
  have hdiv_diff : m ∣ (qb - qa) := by
    have h1 : m * (qb / m) + qb % m = qb := Nat.div_add_mod qb m
    have h2 : m * (qa / m) + qa % m = qa := Nat.div_add_mod qa m
    have hqle : qa / m ≤ qb / m := Nat.div_le_div_right hq_lt.le
    refine ⟨qb / m - qa / m, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  have hqb_sub_qa : m ≤ qb - qa := Nat.le_of_dvd (by omega) hdiv_diff
  have hdiv_wrap : m ∣ (m * K - (qb - qa)) := Nat.dvd_sub (dvd_mul_right m K) hdiv_diff
  have hpos_wrap : 0 < m * K - (qb - qa) :=
    Nat.sub_pos_of_lt (lt_of_le_of_lt (Nat.sub_le qb qa) hqb_lt)
  have hwrap_ge : m ≤ m * K - (qb - qa) := Nat.le_of_dvd hpos_wrap hdiv_wrap
  have ha_decomp : s * qa + a % s = a := Nat.div_add_mod a s
  have hb_decomp : s * qb + b % s = b := Nat.div_add_mod b s
  have hra : a % s < s := Nat.mod_lt a hs
  have hrb : b % s < s := Nat.mod_lt b hs
  have hab : a < b := by
    have hstep : s * (qa + 1) ≤ s * qb := Nat.mul_le_mul_left s (by omega)
    rw [mul_add, mul_one] at hstep
    omega
  have hvu : (v - u).val = b - a := zmod_val_sub_of_le hab.le
  have huv : (u - v).val = m * s * K - (b - a) := by
    have hneg : u - v = -(v - u) := by ring
    rw [hneg, zmod_val_neg_of_pos (by omega : 0 < (v - u).val), hvu]
  cases m with
  | zero => omega
  | succ m' =>
    have h1 : m' * s < b - a := by
      have hstep : s * (qa + (m' + 1)) ≤ s * qb := Nat.mul_le_mul_left s (by omega)
      have hexp : s * (qa + (m' + 1)) = s * qa + s + m' * s := by ring
      omega
    have h2 : m' * s < (m' + 1) * s * K - (b - a) := by
      have hstep : s * (qb + (m' + 1)) ≤ s * ((m' + 1) * K + qa) :=
        Nat.mul_le_mul_left s (by omega)
      have hexp1 : s * (qb + (m' + 1)) = s * qb + s + m' * s := by ring
      have hexp2 : s * ((m' + 1) * K + qa) = (m' + 1) * s * K + s * qa := by ring
      omega
    unfold torusCoordDist
    rw [huv, hvu]
    simpa using lt_min h2 h1

/-- **3D Same-Color Tile Separation Theorem**:
Any two sites in distinct tiles of the same color on `Torus3D (m * s * K)` satisfy
`torusLinfDist (m * s * K) x y > (m - 1) * s`. -/
theorem same_color_tiles_separated {m s K : ℕ} (hm : 2 ≤ m) (hs : 1 ≤ s) (hK : 1 ≤ K)
    (x y : Torus3D (m * s * K))
    (hne : tileIdx3D m s K x ≠ tileIdx3D m s K y)
    (hcol : tileColor3D m s K (by omega) x = tileColor3D m s K (by omega) y) :
    (m - 1) * s < torusLinfDist (m * s * K) x y := by
  have hex : ∃ d : Fin 3, (x d).val / s ≠ (y d).val / s := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨d, hd⟩
  have hcd : ((x d).val / s) % m = ((y d).val / s) % m := by
    have := congrArg (fun f => (f d).val) hcol
    simpa [tileColor3D] using this
  exact lt_of_lt_of_le (same_color_1d_separated hm hs hK (x d) (y d) hd hcd)
    (torusCoordDist_le_torusLinfDist (m * s * K) x y d)

/-- **Enlarged Same-Color Box Separation**:
If `x'` lies within `r` of a site `x` and `y'` lies within `r` of a site `y` in a distinct
same-color tile, then `torusLinfDist x' y' > (m - 1) * s - 2 * r`. -/
theorem enlarged_same_color_boxes_separated {m s K r : ℕ} (hm : 2 ≤ m) (hs : 1 ≤ s) (hK : 1 ≤ K)
    (x y x' y' : Torus3D (m * s * K))
    (hne : tileIdx3D m s K x ≠ tileIdx3D m s K y)
    (hcol : tileColor3D m s K (by omega) x = tileColor3D m s K (by omega) y)
    (hx : torusLinfDist (m * s * K) x x' ≤ r)
    (hy : torusLinfDist (m * s * K) y y' ≤ r) :
    (m - 1) * s - 2 * r < torusLinfDist (m * s * K) x' y' ∨ (m - 1) * s < 2 * r := by
  have hNe : NeZero (m * s * K) := ⟨by positivity⟩
  have hsep := same_color_tiles_separated hm hs hK x y hne hcol
  have htri1 := torusLinfDist_triangle x x' y
  have htri2 := torusLinfDist_triangle x' y' y
  rw [torusLinfDist_symm _ y' y] at htri2
  omega

/-- Connection to `AndersonTools.Freedman.exists_color_buffer` for `N_c = m³` colors. -/
theorem torus_coloring_buffer {m : ℕ} (hm : 1 ≤ m) :
    ∃ d : ℝ, 0 < d ∧ d < min (1 / (10 : ℝ) ^ 27) (Freedman.etaPar / (100 * ((m ^ 3 : ℕ) : ℝ))) ∧
      ∀ l : ℕ, l ≤ m ^ 3 →
        Freedman.deltaPar / 2 + Freedman.etaPar / 8 <
          Freedman.deltaPar / 2 + Freedman.etaPar / 4 - (l : ℝ) * d :=
  Freedman.exists_color_buffer (m ^ 3) (Nat.one_le_pow 3 m (by omega))

private lemma div_mod_mul_eq (a s N : ℕ) (hs : 0 < s) (hN : 0 < N) :
    (a % (N * s)) / s = (a / s) % N := by
  have h1 : N * s * (a / (N * s)) + a % (N * s) = a := Nat.div_add_mod a (N * s)
  have h2 : a / s = (a / (N * s)) * N + (a % (N * s)) / s := by
    have hmul : N * s * (a / (N * s)) = ((a / (N * s)) * N) * s := by ring
    conv_lhs => rw [← h1, hmul, add_comm]
    rw [Nat.add_mul_div_right _ _ hs, add_comm]
  have hlt : (a % (N * s)) / s < N := (Nat.div_lt_iff_lt_mul hs).mpr (Nat.mod_lt a (Nat.mul_pos hN hs))
  rw [h2, Nat.mul_add_mod_of_lt hlt]

open Classical in
/-- **1D Bounded Overlap of Enlarged Periodic Tiles**:
Every point `x ∈ ZMod (m * s * K)` lies within distance `k * s` of at most `2 * k + 4`
tiles of side `s` (completely independent of torus size `K`!). -/
theorem enlarged_tile_1d_overlap {m s K k : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (hK : 1 ≤ K)
    (x : ZMod (m * s * K)) :
    (Finset.univ.filter (fun q : Fin (m * K) =>
      ∃ y : ZMod (m * s * K), y.val / s = q.1 ∧ torusCoordDist (m * s * K) x y ≤ k * s)).card
      ≤ 2 * k + 4 := by
  let S_src : Finset (Fin (m * K)) := Finset.univ.filter (fun q : Fin (m * K) =>
      ∃ y : ZMod (m * s * K), y.val / s = q.1 ∧ torusCoordDist (m * s * K) x y ≤ k * s)
  change S_src.card ≤ 2 * k + 4
  let N := m * K
  have hN : 0 < N := Nat.mul_pos hm hK
  have hNeN : NeZero N := ⟨hN.ne'⟩
  let qx : ZMod N := ((x.val / s : ℕ) : ZMod N)
  let fwd : Finset (ZMod N) := (Finset.range (k + 2)).image (fun δ : ℕ => qx + (δ : ZMod N))
  let bwd : Finset (ZMod N) := (Finset.range (k + 2)).image (fun δ : ℕ => qx - (δ : ZMod N))
  have hsub : S_src.image (fun q : Fin N => (q.1 : ZMod N)) ⊆ fwd ∪ bwd := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
    dsimp only [S_src] at hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨y, hyq, hdist⟩
    have hNeL : NeZero (m * s * K) := ⟨by positivity⟩
    have hL : m * s * K = N * s := by dsimp only [N]; ring
    have hstep_fwd : ∀ u v : ZMod (m * s * K), (v - u).val ≤ k * s →
        ∃ δ < k + 2, ((v.val / s : ℕ) : ZMod N) = ((u.val / s : ℕ) : ZMod N) + (δ : ZMod N) := by
      intro u v hvu
      let d := (v - u).val
      have hv_eq : v = u + (d : ZMod (m * s * K)) := by
        dsimp only [d]; rw [ZMod.natCast_zmod_val]; ring
      have hd_val : (d : ZMod (m * s * K)).val = d := ZMod.val_natCast_of_lt (v - u).val_lt
      have hv_val : v.val = (u.val + d) % (N * s) :=
        calc v.val = (u + (d : ZMod (m * s * K))).val := by rw [hv_eq]
          _ = (u.val + d) % (m * s * K) := by rw [ZMod.val_add, hd_val]
          _ = (u.val + d) % (N * s) := congrArg (fun t => (u.val + d) % t) hL
      have hdiv : v.val / s = ((u.val + d) / s) % N := by rw [hv_val, div_mod_mul_eq _ s N hs hN]
      have hlo : u.val / s ≤ (u.val + d) / s := Nat.div_le_div_right (Nat.le_add_right _ _)
      have hhi : (u.val + d) / s < u.val / s + (k + 2) := by
        rw [Nat.div_lt_iff_lt_mul hs]
        have hu := Nat.div_add_mod u.val s; have hrm := Nat.mod_lt u.val hs
        have hexp : (u.val / s + (k + 2)) * s = s * (u.val / s) + k * s + 2 * s := by ring
        omega
      refine ⟨(u.val + d) / s - u.val / s, by omega, ?_⟩
      rw [hdiv, ZMod.natCast_mod, ← Nat.cast_add, show u.val / s + ((u.val + d) / s - u.val / s) = (u.val + d) / s by omega]
    rcases le_or_gt (y - x).val (x - y).val with hdir | hdir
    · rcases hstep_fwd x y (by unfold torusCoordDist at hdist; rwa [min_eq_right hdir] at hdist) with ⟨δ, hδ, heq⟩
      rw [hyq] at heq
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨δ, Finset.mem_range.mpr hδ, heq.symm⟩)
    · rcases hstep_fwd y x (by unfold torusCoordDist at hdist; rwa [min_eq_left hdir.le] at hdist) with ⟨δ, hδ, heq⟩
      rw [hyq] at heq
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨δ, Finset.mem_range.mpr hδ, by dsimp only [qx]; rw [heq]; ring⟩)
  have hinj : Function.Injective (fun q : Fin N => (q.1 : ZMod N)) := fun q₁ q₂ h => by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt q₁.2, ZMod.val_natCast_of_lt q₂.2] at hv; exact Fin.ext hv
  calc S_src.card = (S_src.image (fun q : Fin N => (q.1 : ZMod N))).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (fwd ∪ bwd).card := Finset.card_le_card hsub
    _ ≤ fwd.card + bwd.card := Finset.card_union_le fwd bwd
    _ ≤ (Finset.range (k + 2)).card + (Finset.range (k + 2)).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * k + 4 := by simp; omega

open Classical in
/-- **3D Bounded Overlap of Enlarged Periodic Tiles**:
Every site `x ∈ Torus3D (m * s * K)` meets at most `(2 * k + 4)³` enlarged tiles of radius `k * s`,
completely independent of torus side `L`! -/
theorem enlarged_tile_bounded_overlap {m s K k : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (hK : 1 ≤ K)
    (x : Torus3D (m * s * K)) :
    (Finset.univ.filter (fun q : Fin 3 → Fin (m * K) =>
      ∃ y : Torus3D (m * s * K),
        (∀ d : Fin 3, (y d).val / s = (q d).1) ∧
        torusLinfDist (m * s * K) x y ≤ k * s)).card
      ≤ (2 * k + 4) ^ 3 := by
  let S1 : Fin 3 → Finset (Fin (m * K)) := fun d =>
    Finset.univ.filter (fun q : Fin (m * K) =>
      ∃ y : ZMod (m * s * K), y.val / s = q.1 ∧ torusCoordDist (m * s * K) (x d) y ≤ k * s)
  have hsub :
      Finset.univ.filter (fun q : Fin 3 → Fin (m * K) =>
        ∃ y : Torus3D (m * s * K),
          (∀ d : Fin 3, (y d).val / s = (q d).1) ∧
          torusLinfDist (m * s * K) x y ≤ k * s) ⊆
      Fintype.piFinset S1 := by
    intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨y, hyq, hdist⟩
    rw [Fintype.mem_piFinset]
    intro d
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y d, hyq d,
      (torusCoordDist_le_torusLinfDist _ x y d).trans hdist⟩
  calc
    (Finset.univ.filter _).card ≤ (Fintype.piFinset S1).card := Finset.card_le_card hsub
    _ = ∏ d : Fin 3, (S1 d).card := Fintype.card_piFinset S1
    _ ≤ ∏ _d : Fin 3, (2 * k + 4) :=
        Finset.prod_le_prod fun d _ => enlarged_tile_1d_overlap hm hs hK (x d)
    _ = (2 * k + 4) ^ 3 := by simp

end TorusColoring

/-! ### 4B. Bounded-Overlap Operator & Form Summation -/

section BoundedOverlapSummation

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **Volume-Free Bounded-Overlap Operator-Norm Summation**:
If localized matrices `J a` are supported on `Q a × Q a` with `‖J a‖_op ≤ ε`, and every site `i ∈ Ω`
lies in at most `M_ov` cubes `Q a`, then `‖∑_a J a‖_op ≤ M_ov · ε` (NO factor for total tile count!). -/
theorem bounded_overlap_opNorm_sum
    (Q : ι → Finset Ω) (J : ι → Matrix Ω Ω ℂ) {M_ov : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hsupp : ∀ a i j, J a i j ≠ 0 → i ∈ Q a ∧ j ∈ Q a) (hJ : ∀ a, Traces.OpNormLe (J a) ε)
    (hov : ∀ i : Ω, (Finset.univ.filter (fun a => i ∈ Q a)).card ≤ M_ov) :
    Traces.OpNormLe (∑ a : ι, J a) ((M_ov : ℝ) * ε) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg M_ov) hε, fun v => ?_⟩
  let w : Ω → ℂ := (∑ a : ι, J a) *ᵥ v
  have hproj_apply : ∀ (a : ι) (u : Ω → ℂ) (i : Ω),
      (Traces.projMat (Q a) *ᵥ u) i = if i ∈ Q a then u i else 0 := fun a u i => by
    rw [Traces.projMat, Matrix.mulVec_diagonal]; by_cases hi : i ∈ Q a <;> simp [hi]
  have hsqrt_proj : ∀ u : Ω → ℂ,
      Real.sqrt (∑ a : ι, Traces.vecNormSq (Traces.projMat (Q a) *ᵥ u)) ≤
        Real.sqrt (M_ov : ℝ) * Traces.vecNorm u := fun u => by
    have hsum : ∑ a : ι, Traces.vecNormSq (Traces.projMat (Q a) *ᵥ u) ≤ (M_ov : ℝ) * Traces.vecNormSq u := by
      have hpt : ∀ a : ι, Traces.vecNormSq (Traces.projMat (Q a) *ᵥ u) = ∑ i : Ω, if i ∈ Q a then ‖u i‖ ^ 2 else 0 :=
        fun a => Finset.sum_congr rfl fun i _ => by rw [hproj_apply]; by_cases hi : i ∈ Q a <;> simp [hi]
      simp_rw [hpt]; rw [Finset.sum_comm]; unfold Traces.vecNormSq; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [show (∑ a : ι, if i ∈ Q a then ‖u i‖ ^ 2 else 0) = ((Finset.univ.filter (fun a => i ∈ Q a)).card : ℝ) * ‖u i‖ ^ 2 by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hov i)) (sq_nonneg _)
    calc Real.sqrt (∑ a : ι, Traces.vecNormSq (Traces.projMat (Q a) *ᵥ u))
        ≤ Real.sqrt ((M_ov : ℝ) * Traces.vecNormSq u) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (M_ov : ℝ) * Traces.vecNorm u := by rw [Real.sqrt_mul (Nat.cast_nonneg M_ov), Traces.vecNorm]
  have hloc_inner : ∀ a : ι,
      Traces.cInner w (J a *ᵥ v) = Traces.cInner (Traces.projMat (Q a) *ᵥ w) (J a *ᵥ (Traces.projMat (Q a) *ᵥ v)) := fun a => by
    refine Finset.sum_congr rfl fun i _ => ?_
    change star (w i) * (∑ j : Ω, J a i j * v j) =
      star ((Traces.projMat (Q a) *ᵥ w) i) * (∑ j : Ω, J a i j * (Traces.projMat (Q a) *ᵥ v) j)
    rw [hproj_apply]; simp_rw [hproj_apply]
    by_cases hi : i ∈ Q a
    · simp only [hi, ↓reduceIte]; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ Q a
      · simp [hj]
      · have h0 : J a i j = 0 := by by_contra hne; exact hj (hsupp a i j hne).2
        simp [h0]
    · simp only [hi, ↓reduceIte, star_zero, zero_mul]
      have h0 : (∑ j : Ω, J a i j * v j) = 0 := Finset.sum_eq_zero fun j _ => by
        have hJ0 : J a i j = 0 := by by_contra hne; exact hi (hsupp a i j hne).1
        simp [hJ0]
      simp [h0]
  have hw_mul : w = ∑ a : ι, J a *ᵥ v := funext fun i => by
    simp only [w, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
  have hcs_sum : ∑ a : ι, Traces.vecNorm (Traces.projMat (Q a) *ᵥ w) * Traces.vecNorm (Traces.projMat (Q a) *ᵥ v) ≤
      (M_ov : ℝ) * Traces.vecNorm w * Traces.vecNorm v := by
    have hsq := Traces.real_sum_mul_sq_le (Finset.univ : Finset ι)
      (fun a => Traces.vecNorm (Traces.projMat (Q a) *ᵥ w)) (fun a => Traces.vecNorm (Traces.projMat (Q a) *ᵥ v))
    simp_rw [Traces.vecNorm_sq] at hsq
    calc ∑ a : ι, Traces.vecNorm (Traces.projMat (Q a) *ᵥ w) * Traces.vecNorm (Traces.projMat (Q a) *ᵥ v)
        ≤ Real.sqrt (∑ a : ι, Traces.vecNormSq (Traces.projMat (Q a) *ᵥ w)) *
            Real.sqrt (∑ a : ι, Traces.vecNormSq (Traces.projMat (Q a) *ᵥ v)) := by
          rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Traces.vecNormSq_nonneg _)]
          exact Real.le_sqrt_of_sq_le hsq
      _ ≤ (Real.sqrt (M_ov : ℝ) * Traces.vecNorm w) * (Real.sqrt (M_ov : ℝ) * Traces.vecNorm v) :=
          mul_le_mul (hsqrt_proj w) (hsqrt_proj v) (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Traces.vecNorm_nonneg _))
      _ = (M_ov : ℝ) * Traces.vecNorm w * Traces.vecNorm v := by
          calc _ = (Real.sqrt (M_ov : ℝ) * Real.sqrt (M_ov : ℝ)) * Traces.vecNorm w * Traces.vecNorm v := by ring
            _ = (M_ov : ℝ) * Traces.vecNorm w * Traces.vecNorm v := by rw [Real.mul_self_sqrt (Nat.cast_nonneg M_ov)]
  have hcs_main : Traces.vecNormSq w ≤ (M_ov : ℝ) * ε * Traces.vecNorm w * Traces.vecNorm v := by
    have hinner_eq : Traces.cInner w w = ∑ a : ι, Traces.cInner w (J a *ᵥ v) := by
      conv_lhs => arg 2; rw [hw_mul]
      exact Traces.cInner_sum_right Finset.univ w (fun a => J a *ᵥ v)
    have h1 : Traces.vecNormSq w ≤ ∑ a : ι, ‖Traces.cInner w (J a *ᵥ v)‖ := by
      rw [← Traces.cInner_self_re w]; exact (Complex.re_le_norm _).trans (by rw [hinner_eq]; exact norm_sum_le _ _)
    have h2 : ∑ a : ι, ‖Traces.cInner w (J a *ᵥ v)‖ ≤
        ε * ∑ a : ι, Traces.vecNorm (Traces.projMat (Q a) *ᵥ w) * Traces.vecNorm (Traces.projMat (Q a) *ᵥ v) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
      rw [hloc_inner a]
      calc ‖Traces.cInner (Traces.projMat (Q a) *ᵥ w) (J a *ᵥ (Traces.projMat (Q a) *ᵥ v))‖
          ≤ Traces.vecNorm (Traces.projMat (Q a) *ᵥ w) * (ε * Traces.vecNorm (Traces.projMat (Q a) *ᵥ v)) :=
            (Traces.norm_cInner_le _ _).trans (mul_le_mul_of_nonneg_left ((hJ a).2 _) (Traces.vecNorm_nonneg _))
        _ = ε * (Traces.vecNorm (Traces.projMat (Q a) *ᵥ w) * Traces.vecNorm (Traces.projMat (Q a) *ᵥ v)) := by ring
    calc Traces.vecNormSq w ≤ ε * ((M_ov : ℝ) * Traces.vecNorm w * Traces.vecNorm v) :=
          (h1.trans h2).trans (mul_le_mul_of_nonneg_left hcs_sum hε)
      _ = (M_ov : ℝ) * ε * Traces.vecNorm w * Traces.vecNorm v := by ring
  change Traces.vecNorm w ≤ (M_ov : ℝ) * ε * Traces.vecNorm v
  by_cases hw0 : Traces.vecNorm w = 0
  · rw [hw0]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg M_ov) hε) (Traces.vecNorm_nonneg v)
  · have hw_pos : 0 < Traces.vecNorm w := lt_of_le_of_ne (Traces.vecNorm_nonneg w) (Ne.symm hw0)
    rw [← Traces.vecNorm_sq] at hcs_main; nlinarith

omit [DecidableEq ι] in
/-- **Volume-Free Bounded-Overlap Quadratic-Form Summation**:
Local signed form bounds `|L a f| ≤ ε · E_loc a f` with bounded overlap `∑_a E_loc a f ≤ M_ov · E f`
sum to `|∑_a L a f| ≤ M_ov · ε · E f` with NO tile-count factor. -/
theorem bounded_overlap_quadForm_sum {F : Type*}
    (L E_loc : ι → F → ℝ) (E : F → ℝ) {M_ov ε : ℝ} (hε : 0 ≤ ε)
    (hL : ∀ a f, |L a f| ≤ ε * E_loc a f)
    (hov : ∀ f, ∑ a : ι, E_loc a f ≤ M_ov * E f) (f : F) :
    |∑ a : ι, L a f| ≤ M_ov * ε * E f := by
  calc
    |∑ a : ι, L a f| ≤ ∑ a : ι, |L a f| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : ι, ε * E_loc a f := Finset.sum_le_sum fun a _ => hL a f
    _ = ε * ∑ a : ι, E_loc a f := (Finset.mul_sum _ _ _).symm
    _ ≤ ε * (M_ov * E f) := mul_le_mul_of_nonneg_left (hov f) hε
    _ = M_ov * ε * E f := by ring

/-- Bounded diagonal pullback congruence preserves operator norm. -/
theorem pullback_diag_congr_opNorm
    (d_L d_R : Ω → ℂ) (J : Matrix Ω Ω ℂ) {B_L B_R ε : ℝ}
    (hBL : 0 ≤ B_L) (hBR : 0 ≤ B_R)
    (hdL : ∀ i, ‖d_L i‖ ≤ B_L) (hdR : ∀ i, ‖d_R i‖ ≤ B_R)
    (hJ : Traces.OpNormLe J ε) :
    Traces.OpNormLe (Matrix.diagonal d_L * J * Matrix.diagonal d_R) (B_L * ε * B_R) :=
  Traces.opNormLe_mul
    (Traces.opNormLe_mul (Traces.opNormLe_diagonal d_L hBL hdL) hJ)
    (Traces.opNormLe_diagonal d_R hBR hdR)

omit [Fintype ι] [DecidableEq ι] in
/-- **Scalar Accumulation Across Bounded-Overlap Tiles**:
If each row/pair meets at most `M_ov` active tiles with per-tile allowance `δ_loc`, plus conversion
offset `δ_conv` and remote tail `δ_tail`, then total accumulation is at most
`M_ov · δ_loc + δ_conv + δ_tail`, independent of volume. -/
theorem sweep_scalar_accumulation
    (nearTiles : Finset ι) (tileContrib : ι → ℝ) {x₀ x_end M_ov δ_loc δ_conv δ_tail : ℝ}
    (hcard : (nearTiles.card : ℝ) ≤ M_ov) (hδ : 0 ≤ δ_loc)
    (hloc : ∀ a ∈ nearTiles, tileContrib a ≤ δ_loc)
    (htot : x_end ≤ x₀ + (∑ a ∈ nearTiles, tileContrib a) + δ_conv + δ_tail) :
    x_end ≤ x₀ + M_ov * δ_loc + δ_conv + δ_tail := by
  have hsum : ∑ a ∈ nearTiles, tileContrib a ≤ M_ov * δ_loc := by
    calc
      ∑ a ∈ nearTiles, tileContrib a ≤ ∑ _a ∈ nearTiles, δ_loc := Finset.sum_le_sum hloc
      _ = (nearTiles.card : ℝ) * δ_loc := by simp
      _ ≤ M_ov * δ_loc := mul_le_mul_of_nonneg_right hcard hδ
  linarith

/-- **Color-by-Color Weighted Defect Induction**:
Using the color buffer `d` from `Freedman.exists_color_buffer Nc`, stepping through colors
`l = 0, ..., Nc - 1` with per-color threshold `t^{δ/2 + η/4 - (l+1) d}` terminates at sweep end
with `S_end ≤ t^{δ/2 + η/8}` (strict slack for `0 < t ≤ 1`). -/
theorem sweep_color_defect_induction
    {Nc : ℕ} (hNc : 1 ≤ Nc) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ d : ℝ, 0 < d ∧ d < min (1 / (10 : ℝ) ^ 27) (Freedman.etaPar / (100 * (Nc : ℝ))) ∧
      ∀ (S : ℕ → ℝ),
        S 0 ≤ t ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 4) →
        (∀ l < Nc,
          S l ≤ t ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 4 - (l : ℝ) * d) →
          S (l + 1) ≤ t ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 4 - ((l + 1 : ℕ) : ℝ) * d)) →
        S Nc ≤ t ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 8) := by
  rcases Freedman.exists_color_buffer Nc hNc with ⟨d, hd0, hd_lt, hbuf⟩
  refine ⟨d, hd0, hd_lt, fun S hS0 hstep => ?_⟩
  have hind : ∀ l ≤ Nc,
      S l ≤ t ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 4 - (l : ℝ) * d) := by
    intro l hl
    induction l with
    | zero => simpa using hS0
    | succ l ih => exact hstep l (Nat.lt_of_succ_le hl) (ih (Nat.le_of_succ_le hl))
  have hfinal := hind Nc le_rfl
  have hexp := hbuf Nc le_rfl
  exact hfinal.trans (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hexp.le)

end BoundedOverlapSummation

/-! ### 4C. Sweep Endpoint Rescaling, Sharp Slack & Summable Drifts -/

section SweepEndpointRescaling

/-- **Sweep Endpoint Rescaling**:
Rescaling clock `t ↦ t' = q t`, fourth sum `H_i ↦ q² H_i`, weighted defect `S_i ↦ q S_i`,
and leaving lag `|U_i|` unrescaled yields:
1. `q² H_i / (t')^{1+δ} = q^{1-δ} · (H_i / t^{1+δ})`, with strict contraction `q^{1-δ} < 1`.
2. `q S_i ≤ (t')^{δ/2 + η/8}` whenever `S_i ≤ t^{δ/2 + η/8}`.
3. `|U_i| ≤ (C q^{-s}) (t')^s` whenever `|U_i| ≤ C t^s`. -/
theorem sweep_endpoint_rescaling
    {t q H_i S_i U_abs C : ℝ} (ht : 0 < t) (hq0 : 0 < q) (hq1 : q < 1)
    (hS : S_i ≤ t ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 8))
    (hU : U_abs ≤ C * t ^ Freedman.sPar) :
    let t' := q * t
    q ^ 2 * H_i / t' ^ (1 + Freedman.deltaPar) =
        q ^ (1 - Freedman.deltaPar) * (H_i / t ^ (1 + Freedman.deltaPar)) ∧
      q ^ (1 - Freedman.deltaPar) < 1 ∧
      q * S_i ≤ t' ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 8) ∧
      U_abs ≤ (C * q ^ (-Freedman.sPar)) * t' ^ Freedman.sPar := by
  intro t'
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [t']; rw [Real.mul_rpow hq0.le ht.le, show q ^ (2 : ℕ) = q ^ (2 : ℝ) from (Real.rpow_natCast q 2).symm]
    have hq_pow : q ^ (2 : ℝ) / q ^ (1 + Freedman.deltaPar) = q ^ (1 - Freedman.deltaPar) := by
      rw [← Real.rpow_sub hq0]; congr 1; ring
    have hq_ne : q ^ (1 + Freedman.deltaPar) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
    have ht_ne : t ^ (1 + Freedman.deltaPar) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    rw [← hq_pow]; field_simp [hq_ne, ht_ne]
  · exact Real.rpow_lt_one hq0.le hq1 (by unfold Freedman.deltaPar; norm_num)
  · dsimp only [t']; rw [Real.mul_rpow hq0.le ht.le]
    have hq_le : q ≤ q ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 8) := by
      calc q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by unfold Freedman.deltaPar Freedman.etaPar; norm_num)
    exact (mul_le_mul_of_nonneg_left hS hq0.le).trans (mul_le_mul_of_nonneg_right hq_le (Real.rpow_nonneg ht.le _))
  · dsimp only [t']; rw [Real.mul_rpow hq0.le ht.le]
    have hcancel : q ^ (-Freedman.sPar) * q ^ Freedman.sPar = 1 := by
      rw [← Real.rpow_add hq0, neg_add_cancel, Real.rpow_zero]
    have heq : (C * q ^ (-Freedman.sPar)) * (q ^ Freedman.sPar * t ^ Freedman.sPar) = C * t ^ Freedman.sPar := by
      calc _ = C * (q ^ (-Freedman.sPar) * q ^ Freedman.sPar) * t ^ Freedman.sPar := by ring
        _ = _ := by rw [hcancel, mul_one]
    linarith

/-- **Sharp Diagonal Port-Duality Half-Slack Absorption**:
Reserves half of the strict port-duality slack `(q^k - q) t^k / 2` after the ordinary sweep. -/
theorem sweep_sharp_diag_half_slack
    {q C_err t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC : 0 < C_err) (ht0 : 0 < t)
    (ht_small : t ≤ (((q ^ Freedman.kPar - q) / 2) / C_err) ^
      ((Freedman.aStarPar / 2 - Freedman.kPar)⁻¹)) :
    1 + q * t ^ Freedman.kPar + C_err * t ^ (Freedman.aStarPar / 2) ≤
      1 + (q * t) ^ Freedman.kPar - ((q ^ Freedman.kPar - q) / 2) * t ^ Freedman.kPar := by
  have hk1 : Freedman.kPar < 1 := by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num
  have hslack : 0 < q ^ Freedman.kPar - q := Freedman.port_duality_slack_pos hq0 hq1 hk1
  have hdiff : 0 < Freedman.aStarPar / 2 - Freedman.kPar := sub_pos.mpr Freedman.half_aStar_gt_k
  have hpow : t ^ (Freedman.aStarPar / 2 - Freedman.kPar) ≤ ((q ^ Freedman.kPar - q) / 2) / C_err := by
    calc _ ≤ ((((q ^ Freedman.kPar - q) / 2) / C_err) ^ ((Freedman.aStarPar / 2 - Freedman.kPar)⁻¹)) ^
            (Freedman.aStarPar / 2 - Freedman.kPar) := Real.rpow_le_rpow ht0.le ht_small hdiff.le
      _ = _ := by rw [← Real.rpow_mul (div_nonneg (by linarith) hC.le), inv_mul_cancel₀ hdiff.ne', Real.rpow_one]
  have hCerr_le : C_err * t ^ (Freedman.aStarPar / 2) ≤ ((q ^ Freedman.kPar - q) / 2) * t ^ Freedman.kPar := by
    rw [show t ^ (Freedman.aStarPar / 2) = t ^ (Freedman.aStarPar / 2 - Freedman.kPar) * t ^ Freedman.kPar by
      rw [← Real.rpow_add ht0]; congr 1; ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hC).mp hpow) (Real.rpow_nonneg ht0.le _)
  linarith [Replay.port_duality_slack_decomp hq0.le ht0.le (k := Freedman.kPar)]

/-- **Summable Multi-Stage Coordinate & Auxiliary Report Drifts**:
Reuses `AndersonTools.Freedman.geometric_clock_sum_le` to bound both power-law reset
drifts `∑_{j < N} C t_j^θ` and auxiliary report drifts `∑_{j < N} C √(w t_j)` uniformly in `N`. -/
theorem sweep_summable_drifts
    {t0 q w C θ : ℝ} (ht0 : 0 < t0) (hq0 : 0 < q) (hq1 : q < 1)
    (hw : 0 ≤ w) (hC : 0 ≤ C) (hθ : 0 < θ) (N : ℕ) :
    (∑ j ∈ Finset.range N, C * (t0 * q ^ j) ^ θ ≤ C * t0 ^ θ / (1 - q ^ θ)) ∧
      (∑ j ∈ Finset.range N, C * Real.sqrt (w * (t0 * q ^ j)) ≤
        C * Real.sqrt w * Real.sqrt t0 / (1 - Real.sqrt q)) := by
  constructor
  · rw [← Finset.mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Freedman.geometric_clock_sum_le ht0 hq0 hq1 hθ N) hC
  · have hterm : ∀ j : ℕ, C * Real.sqrt (w * (t0 * q ^ j)) =
        (C * Real.sqrt w) * (t0 * q ^ j) ^ (1 / 2 : ℝ) := by
      intro j
      rw [Real.sqrt_mul hw, Real.sqrt_eq_rpow (t0 * q ^ j)]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum := Freedman.geometric_clock_sum_le ht0 hq0 hq1 (by norm_num : (0 : ℝ) < 1 / 2) N
    rw [← Real.sqrt_eq_rpow t0, ← Real.sqrt_eq_rpow q] at hsum
    calc
      C * Real.sqrt w * ∑ j ∈ Finset.range N, (t0 * q ^ j) ^ (1 / 2 : ℝ)
          ≤ C * Real.sqrt w * (Real.sqrt t0 / (1 - Real.sqrt q)) :=
            mul_le_mul_of_nonneg_left hsum (mul_nonneg hC (Real.sqrt_nonneg w))
      _ = C * Real.sqrt w * Real.sqrt t0 / (1 - Real.sqrt q) := by ring

end SweepEndpointRescaling

end ColoringOverlapAndRescaling

/-!
================================================================================
## Section 5: Simultaneous Multi-Block Commit — Separation, Snapshot Invariance & Survivor Bounds

================================================================================
-/

section SimultaneousCommitSurvivors

/-! ### 5A. Clearing Separation Geometry, Snapshot Invariance & Exact Exponent Margins -/

/-- **Padded Cut-Box Disjointness & Separation**:
If distinct eligible clearing cores `cores a, cores b` are separated by `> R_sep`, and each
padded cut box `boxes a` lies inside the `R_pad`-neighborhood of `cores a` with `2 R_pad ≤ R_sep`,
then distinct cut boxes are pairwise disjoint and separated by `> R_sep - 2 R_pad`. -/
theorem clearing_boxes_disjoint {Site ι : Type*} [DecidableEq Site]
    (dist : Site → Site → ℕ)
    (hsym : ∀ x y, dist x y = dist y x)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hself : ∀ x, dist x x = 0)
    (cores boxes : ι → Finset Site) (R_sep R_pad : ℕ)
    (hsep : ∀ a b, a ≠ b → ∀ x ∈ cores a, ∀ y ∈ cores b, R_sep < dist x y)
    (hpad : ∀ a, ∀ u ∈ boxes a, ∃ x ∈ cores a, dist u x ≤ R_pad)
    (hmargin : 2 * R_pad ≤ R_sep) :
    (∀ a b, a ≠ b → ∀ u ∈ boxes a, ∀ v ∈ boxes b, R_sep - 2 * R_pad < dist u v) ∧
      (∀ a b, a ≠ b → Disjoint (boxes a) (boxes b)) := by
  have hdist_boxes : ∀ a b, a ≠ b → ∀ u ∈ boxes a, ∀ v ∈ boxes b, R_sep - 2 * R_pad < dist u v := by
    intro a b hab u hu v hv
    rcases hpad a u hu with ⟨x, hx, hux⟩
    rcases hpad b v hv with ⟨y, hy, hvy⟩
    have hxy := hsep a b hab x hx y hy
    have h1 := htri x u y
    have h2 := htri u v y
    rw [hsym x u] at h1
    omega
  refine ⟨hdist_boxes, fun a b hab => Finset.disjoint_left.mpr fun u hua hub => ?_⟩
  have hgt := hdist_boxes a b hab u hua u hub
  rw [hself u] at hgt
  omega

/-- **Simultaneous Commit Snapshot Invariance**:
When distinct clearing groups `b ∈ S` edit only entries inside `boxes b`, and `boxes` are pairwise
disjoint, installing ANY subset `S` of groups not containing `a` leaves the cut submatrix on
`boxes a` IDENTICAL to the original preliminary-reset snapshot! -/
theorem simultaneous_commit_snapshot_invariance {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (H₀ : Matrix Ω Ω ℂ) (boxes : ι → Finset Ω) (Δ : ι → Matrix Ω Ω ℂ)
    (hdisj : ∀ a b, a ≠ b → Disjoint (boxes a) (boxes b))
    (hsupp : ∀ b i j, Δ b i j ≠ 0 → i ∈ boxes b ∧ j ∈ boxes b)
    (S : Finset ι) {a : ι} (ha : a ∉ S) :
    Traces.submat (H₀ + ∑ b ∈ S, Δ b) (boxes a) (boxes a) =
      Traces.submat H₀ (boxes a) (boxes a) := by
  ext i j
  simp only [Traces.submat, Matrix.add_apply, Matrix.sum_apply]
  have hzero : ∑ b ∈ S, Δ b i.1 j.1 = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    by_contra hne
    have hbi := (hsupp b i.1 j.1 hne).1
    have hab : a ≠ b := fun h => ha (h ▸ hb)
    exact Finset.disjoint_left.mp (hdisj a b hab) i.2 hbi
  rw [hzero, add_zero]

/-- **Complete Commit Exponent Margin Certificate**:
Reuses `Freedman.clearing_separation_margin`, `Freedman.cut_volume_margin`,
`Freedman.three_e_gt_delta`, `Freedman.eh_gt_e`, `Freedman.second_reset_gamma_gt_quarter_delta`
and proves all remaining strict power margins of the commit. -/
theorem commit_exponent_margins :
    -- From AndersonTools.Freedman (reused directly!):
    0 < (8 : ℝ) - 1 - Freedman.ehPar ∧
    0 < (24 : ℝ) - 1 - Freedman.ehPar ∧
    Freedman.deltaPar < 3 * Freedman.ePar ∧
    Freedman.ePar < Freedman.ehPar ∧
    Freedman.deltaPar / 4 < (3 / 10 : ℝ) * Freedman.deltaPar ∧
    -- survivor `ℓ²`, spatial, and `ℓ⁴` margins:
    Freedman.sPar / 2 < Freedman.ePar / 2 ∧
    Freedman.sPar / 2 < Freedman.ePar - 3 * Freedman.betaPar ∧
    -- weighted defect exponent strictly beats `0.60 δ`:
    (60 / 100 : ℝ) * Freedman.deltaPar < (62 / 100 : ℝ) * Freedman.deltaPar ∧
    (60 / 100 : ℝ) * Freedman.deltaPar < (79 / 100 : ℝ) * Freedman.deltaPar ∧
    (60 / 100 : ℝ) * Freedman.deltaPar <
      Freedman.deltaPar / 2 + (Freedman.ePar - Freedman.nuPar) / 2 ∧
    -- real-form comparison exponents strictly beat `s`:
    Freedman.sPar < 1 / 3 - Freedman.deltaPar / 3 + Freedman.sPar / 3 ∧
    Freedman.sPar < 4 - Freedman.ehPar ∧
    Freedman.sPar < (Freedman.deltaPar - Freedman.ehPar) / 2 ∧
    Freedman.sPar < 1 / 3 + Freedman.deltaPar / 6 - 5 * Freedman.ehPar / 6 ∧
    -- second reset slack ordering `k < a_*/2 < s/2`:
    Freedman.kPar < Freedman.aStarPar / 2 ∧
    Freedman.aStarPar / 2 < Freedman.sPar / 2 := by
  refine ⟨Freedman.clearing_separation_margin, Freedman.cut_volume_margin,
    Freedman.three_e_gt_delta, Freedman.eh_gt_e, Freedman.second_reset_gamma_gt_quarter_delta,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Freedman.half_aStar_gt_k, ?_⟩
  all_goals
    simp only [Freedman.sPar, Freedman.aStarPar, Freedman.ePar, Freedman.ehPar, Freedman.betaPar,
      Freedman.deltaPar, Freedman.nuPar]
    norm_num

/-! ### 5B. Schur Test, Complex-Square Error, `ℓ⁴` Propagation & Weighted Defect -/

section SurvivorBounds

variable {R : Type*} [Fintype R]

/-- **General Schur Test for Matrix Operator Norm**:
If `∀ i, ∑_j ‖A i j‖ ≤ M_r` and `∀ j, ∑_i ‖A i j‖ ≤ M_c`, then `OpNormLe A (√(M_r M_c))`. -/
theorem schur_test_opNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) {M_r M_c : ℝ} (hMr : 0 ≤ M_r) (hMc : 0 ≤ M_c)
    (hrow : ∀ i : m, ∑ j : n, ‖A i j‖ ≤ M_r)
    (hcol : ∀ j : n, ∑ i : m, ‖A i j‖ ≤ M_c) :
    Traces.OpNormLe A (Real.sqrt (M_r * M_c)) := by
  rw [Traces.opNormLe_iff_sq A (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hMr hMc)]
  intro v
  have hrow_sq : ∀ i : m,
      ‖(A *ᵥ v) i‖ ^ 2 ≤ (∑ j : n, ‖A i j‖) * (∑ j : n, ‖A i j‖ * ‖v j‖ ^ 2) := by
    intro i
    have htri : ‖(A *ᵥ v) i‖ ≤ ∑ j : n, Real.sqrt ‖A i j‖ * (Real.sqrt ‖A i j‖ * ‖v j‖) := by
      simp only [Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hcs := Traces.real_sum_mul_sq_le (Finset.univ : Finset n)
      (fun j => Real.sqrt ‖A i j‖) (fun j => Real.sqrt ‖A i j‖ * ‖v j‖)
    have hsq1 : (∑ j : n, (Real.sqrt ‖A i j‖) ^ 2) = ∑ j : n, ‖A i j‖ :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (norm_nonneg _)
    have hsq2 : (∑ j : n, (Real.sqrt ‖A i j‖ * ‖v j‖) ^ 2) = ∑ j : n, ‖A i j‖ * ‖v j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    rw [hsq1, hsq2] at hcs
    have hnn : 0 ≤ ∑ j : n, Real.sqrt ‖A i j‖ * (Real.sqrt ‖A i j‖ * ‖v j‖) :=
      Finset.sum_nonneg fun j _ => by positivity
    exact (sq_le_sq' (by linarith [norm_nonneg ((A *ᵥ v) i)]) htri).trans hcs
  calc
    Traces.vecNormSq (A *ᵥ v)
        ≤ ∑ i : m, (∑ j : n, ‖A i j‖) * (∑ j : n, ‖A i j‖ * ‖v j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hrow_sq i
    _ ≤ ∑ i : m, M_r * (∑ j : n, ‖A i j‖ * ‖v j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hrow i)
              (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
    _ = M_r * ∑ j : n, (∑ i : m, ‖A i j‖) * ‖v j‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ ≤ M_r * ∑ j : n, M_c * ‖v j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hMr
    _ = M_r * M_c * Traces.vecNormSq v := by rw [← Finset.mul_sum, ← mul_assoc]; rfl

/-- Symmetric Schur test: if `‖A i j‖ = ‖A j i‖` and `∀ i, ∑_j ‖A i j‖ ≤ M`, then `OpNormLe A M`. -/
theorem schur_test_symmetric_opNorm (A : Matrix R R ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hsym : ∀ i j, ‖A i j‖ = ‖A j i‖)
    (hrow : ∀ i : R, ∑ j : R, ‖A i j‖ ≤ M) :
    Traces.OpNormLe A M := by
  have hcol : ∀ j : R, ∑ i : R, ‖A i j‖ ≤ M := fun j => by
    have : ∑ i : R, ‖A i j‖ = ∑ i : R, ‖A j i‖ :=
      Finset.sum_congr rfl fun i _ => hsym i j
    rw [this]; exact hrow j
  have h := schur_test_opNorm A hM hM hrow hcol
  simpa [Real.sqrt_mul_self hM] using h

/-- **Complex-Square Survivor Perturbation Bound**:
For complex-symmetric surviving matrices `h_in, h_out : Matrix R R ℂ` (`h_in i j = h_in j i`,
`h_out i j = h_out j i`) with row `ℓ²` bounds `‖(h_in)_i‖₂ ≤ B_h` and `‖(h_out - h_in)_i‖₂ ≤ ε₂`,
the Hadamard-square difference `ΔK i j = h_out i j ^ 2 - h_in i j ^ 2` obeys
`OpNormLe ΔK (ε₂ * (2 * B_h + ε₂))` (giving `O(t^{s/2})` independent of group count!). -/
theorem commit_complex_square_opNorm_bound
    (h_in h_out : Matrix R R ℂ) {B_h ε₂ : ℝ} (hBh : 0 ≤ B_h) (hε : 0 ≤ ε₂)
    (hsym_in : ∀ i j, h_in i j = h_in j i)
    (hsym_out : ∀ i j, h_out i j = h_out j i)
    (hin_l2 : ∀ i : R, Real.sqrt (∑ j : R, ‖h_in i j‖ ^ 2) ≤ B_h)
    (hdh_l2 : ∀ i : R, Real.sqrt (∑ j : R, ‖h_out i j - h_in i j‖ ^ 2) ≤ ε₂) :
    Traces.OpNormLe (fun i j => h_out i j ^ 2 - h_in i j ^ 2) (ε₂ * (2 * B_h + ε₂)) := by
  refine schur_test_symmetric_opNorm _ (mul_nonneg hε (by linarith)) ?_ ?_
  · intro i j; rw [hsym_in i j, hsym_out i j]
  · intro i
    have hfac : ∀ j : R, ‖h_out i j ^ 2 - h_in i j ^ 2‖ ≤
        ‖h_out i j - h_in i j‖ * (2 * ‖h_in i j‖ + ‖h_out i j - h_in i j‖) := by
      intro j
      have hsq : h_out i j ^ 2 - h_in i j ^ 2 =
          (h_out i j - h_in i j) * (2 * h_in i j + (h_out i j - h_in i j)) := by ring
      rw [hsq, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc
        ‖2 * h_in i j + (h_out i j - h_in i j)‖
            ≤ ‖2 * h_in i j‖ + ‖h_out i j - h_in i j‖ := norm_add_le _ _
        _ = 2 * ‖h_in i j‖ + ‖h_out i j - h_in i j‖ := by
            rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hcs : ∑ j : R, ‖h_out i j - h_in i j‖ * ‖h_in i j‖ ≤ ε₂ * B_h := by
      have h1 := Traces.real_sum_mul_sq_le (Finset.univ : Finset R)
        (fun j => ‖h_out i j - h_in i j‖) (fun j => ‖h_in i j‖)
      have h2 : ∑ j : R, ‖h_out i j - h_in i j‖ * ‖h_in i j‖ ≤
          Real.sqrt (∑ j : R, ‖h_out i j - h_in i j‖ ^ 2) *
            Real.sqrt (∑ j : R, ‖h_in i j‖ ^ 2) := by
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Real.le_sqrt_of_sq_le h1
      exact h2.trans (mul_le_mul (hdh_l2 i) (hin_l2 i) (Real.sqrt_nonneg _) hε)
    have hdh_sq : ∑ j : R, ‖h_out i j - h_in i j‖ ^ 2 ≤ ε₂ ^ 2 := by
      have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ j : R, ‖h_out i j - h_in i j‖ ^ 2)]) (hdh_l2 i)
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    calc
      ∑ j : R, ‖h_out i j ^ 2 - h_in i j ^ 2‖
          ≤ ∑ j : R, ‖h_out i j - h_in i j‖ * (2 * ‖h_in i j‖ + ‖h_out i j - h_in i j‖) :=
            Finset.sum_le_sum fun j _ => hfac j
      _ = 2 * (∑ j : R, ‖h_out i j - h_in i j‖ * ‖h_in i j‖) +
            ∑ j : R, ‖h_out i j - h_in i j‖ ^ 2 := by
            have hpt : ∀ j : R,
                ‖h_out i j - h_in i j‖ * (2 * ‖h_in i j‖ + ‖h_out i j - h_in i j‖) =
                  2 * (‖h_out i j - h_in i j‖ * ‖h_in i j‖) + ‖h_out i j - h_in i j‖ ^ 2 := by
              intro j; ring
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * (ε₂ * B_h) + ε₂ ^ 2 := by linarith
      _ = ε₂ * (2 * B_h + ε₂) := by ring

/-- Elementary Young inequality for `p = 4, q = 4/3`: `4 a b³ ≤ a⁴ + 3 b⁴` for all `a, b : ℝ`. -/
lemma young_four_three (a b : ℝ) : 4 * a * b ^ 3 ≤ a ^ 4 + 3 * b ^ 4 := by
  have h1 : 0 ≤ (a - b) ^ 2 * ((a + b) ^ 2 + 2 * b ^ 2) := by positivity
  linarith

/-- Unconditional finite `ℓ⁴` Minkowski inequality:
`(∑_j ‖u j + v j‖⁴)^{1/4} ≤ (∑_j ‖u j‖⁴)^{1/4} + (∑_j ‖v j‖⁴)^{1/4}`. -/
theorem l4_norm_add_le (u v : R → ℂ) :
    (∑ j : R, ‖u j + v j‖ ^ 4) ^ (1 / 4 : ℝ) ≤
      (∑ j : R, ‖u j‖ ^ 4) ^ (1 / 4 : ℝ) + (∑ j : R, ‖v j‖ ^ 4) ^ (1 / 4 : ℝ) := by
  set Su := ∑ j : R, ‖u j‖ ^ 4; set Sv := ∑ j : R, ‖v j‖ ^ 4; set Ss := ∑ j : R, ‖u j + v j‖ ^ 4
  set Ru := Su ^ (1 / 4 : ℝ); set Rv := Sv ^ (1 / 4 : ℝ); set Rs := Ss ^ (1 / 4 : ℝ)
  have hSu : 0 ≤ Su := Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 4
  have hSv : 0 ≤ Sv := Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 4
  have hSs : 0 ≤ Ss := Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 4
  have hRu : 0 ≤ Ru := Real.rpow_nonneg hSu _; have hRv : 0 ≤ Rv := Real.rpow_nonneg hSv _
  have hRs : 0 ≤ Rs := Real.rpow_nonneg hSs _
  have hpow4 : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / 4 : ℝ)) ^ 4 = x := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  by_cases hRs0 : Rs = 0
  · linarith
  have hRs_pos : 0 < Rs := lt_of_le_of_ne hRs (Ne.symm hRs0)
  have hholder : ∀ (a : R → ℝ) (A : ℝ), (∀ j, 0 ≤ a j) → 0 ≤ A → (∑ j : R, a j ^ 4) = A ^ 4 →
      ∑ j : R, a j * ‖u j + v j‖ ^ 3 ≤ A * Rs ^ 3 := fun a A ha hA hAsum => by
    by_cases hA0 : A = 0
    · rw [hA0, zero_pow (by norm_num : 4 ≠ 0)] at hAsum
      have ha0 : ∀ j : R, a j = 0 := fun j => eq_zero_of_pow_eq_zero (le_antisymm
        ((Finset.single_le_sum (f := fun k => a k ^ 4) (fun k _ => pow_nonneg (ha k) 4) (Finset.mem_univ j)).trans hAsum.le)
        (pow_nonneg (ha j) 4))
      simp [ha0, hA0]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun j _ => young_four_three (a j / A) (‖u j + v j‖ / Rs)
      have hlhs : ∑ j : R, 4 * (a j / A) * (‖u j + v j‖ / Rs) ^ 3 = 4 / (A * Rs ^ 3) * ∑ j : R, a j * ‖u j + v j‖ ^ 3 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by field_simp [hA_pos.ne', hRs_pos.ne']
      have hrhs : ∑ j : R, ((a j / A) ^ 4 + 3 * (‖u j + v j‖ / Rs) ^ 4) = 4 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 : ∑ j : R, (a j / A) ^ 4 = 1 := by simp_rw [div_pow]; rw [← Finset.sum_div, hAsum]; exact div_self (pow_pos hA_pos 4).ne'
        have h2 : ∑ j : R, (‖u j + v j‖ / Rs) ^ 4 = 1 := by
          simp_rw [div_pow]; rw [← Finset.sum_div, show (∑ j : R, ‖u j + v j‖ ^ 4) = Rs ^ 4 from (hpow4 Ss hSs).symm]
          exact div_self (pow_pos hRs_pos 4).ne'
        rw [h1, h2]; ring
      rw [hlhs, hrhs] at hsum_le
      have hden_pos : 0 < A * Rs ^ 3 := mul_pos hA_pos (pow_pos hRs_pos 3)
      have hmul := mul_le_mul_of_nonneg_left hsum_le hden_pos.le
      rw [show (A * Rs ^ 3) * (4 / (A * Rs ^ 3) * ∑ j : R, a j * ‖u j + v j‖ ^ 3) =
        4 * ∑ j : R, a j * ‖u j + v j‖ ^ 3 by field_simp [hden_pos.ne']] at hmul
      linarith
  have h1 := hholder (fun j => ‖u j‖) Ru (fun _ => norm_nonneg _) hRu (hpow4 Su hSu).symm
  have h2 := hholder (fun j => ‖v j‖) Rv (fun _ => norm_nonneg _) hRv (hpow4 Sv hSv).symm
  have hSs_le : Rs ^ 4 ≤ (Ru + Rv) * Rs ^ 3 := by
    calc Rs ^ 4 = ∑ j : R, ‖u j + v j‖ * ‖u j + v j‖ ^ 3 := by rw [hpow4 Ss hSs]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ j : R, (‖u j‖ + ‖v j‖) * ‖u j + v j‖ ^ 3 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg (norm_nonneg _) 3)
      _ = (∑ j : R, ‖u j‖ * ‖u j + v j‖ ^ 3) + (∑ j : R, ‖v j‖ * ‖u j + v j‖ ^ 3) := by simp_rw [add_mul, Finset.sum_add_distrib]
      _ ≤ (Ru + Rv) * Rs ^ 3 := by linarith
  nlinarith [pow_pos hRs_pos 3]

/-- **Survivor Fourth-Sum Propagation**. -/
theorem commit_fourth_sum_propagation (h_in h_out : Matrix R R ℂ) {r_in r_d : ℝ} (i : R)
    (hin : (∑ j : R, ‖h_in i j‖ ^ 4) ^ (1 / 4 : ℝ) ≤ r_in)
    (hdh : (∑ j : R, ‖h_out i j - h_in i j‖ ^ 4) ^ (1 / 4 : ℝ) ≤ r_d) :
    (∑ j : R, ‖h_out i j‖ ^ 4) ^ (1 / 4 : ℝ) ≤ r_in + r_d := by
  calc (∑ j : R, ‖h_out i j‖ ^ 4) ^ (1 / 4 : ℝ)
      = (∑ j : R, ‖h_in i j + (h_out i j - h_in i j)‖ ^ 4) ^ (1 / 4 : ℝ) := by
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring_nf
    _ ≤ r_in + r_d := (l4_norm_add_le (fun j => h_in i j) (fun j => h_out i j - h_in i j)).trans (add_le_add hin hdh)

/-- **Weighted Defect Bound After Simultaneous Commit**:
`∑_j F_row j · ‖U j‖² ≤ 2 C_F B_max² + 2 A_max √H √S_a`, independent of group count! -/
theorem commit_weighted_defect_bound
    (F_row : R → ℝ) (a b : R → ℂ) {C_F H A_max S_a B_max : ℝ}
    (hF_nn : ∀ j, 0 ≤ F_row j) (hH : 0 ≤ H) (hA : 0 ≤ A_max) (hSa : 0 ≤ S_a) (hB : 0 ≤ B_max)
    (hF1 : ∑ j : R, F_row j ≤ C_F) (hF2 : ∑ j : R, F_row j ^ 2 ≤ H)
    (ha_max : ∀ j, ‖a j‖ ≤ A_max) (ha_l2 : ∑ j : R, ‖a j‖ ^ 2 ≤ S_a) (hb_max : ∀ j, ‖b j‖ ≤ B_max) :
    ∑ j : R, F_row j * ‖a j + b j‖ ^ 2 ≤ 2 * C_F * B_max ^ 2 + 2 * A_max * Real.sqrt H * Real.sqrt S_a := by
  have hsplit : ∀ j : R, ‖a j + b j‖ ^ 2 ≤ 2 * ‖a j‖ ^ 2 + 2 * ‖b j‖ ^ 2 := fun j => by
    have hsq := sq_le_sq' (by linarith [norm_nonneg (a j + b j), norm_nonneg (a j), norm_nonneg (b j)]) (norm_add_le (a j) (b j))
    nlinarith [sq_nonneg (‖a j‖ - ‖b j‖)]
  have hb_term : ∑ j : R, F_row j * ‖b j‖ ^ 2 ≤ C_F * B_max ^ 2 := by
    calc _ ≤ ∑ j : R, F_row j * B_max ^ 2 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (b j)]) (hb_max j)) (hF_nn j)
      _ = (∑ j : R, F_row j) * B_max ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ C_F * B_max ^ 2 := mul_le_mul_of_nonneg_right hF1 (sq_nonneg _)
  have ha_term : ∑ j : R, F_row j * ‖a j‖ ^ 2 ≤ A_max * Real.sqrt H * Real.sqrt S_a := by
    have ha4 : ∑ j : R, ‖a j‖ ^ 4 ≤ A_max ^ 2 * S_a := by
      calc ∑ j : R, ‖a j‖ ^ 4 = ∑ j : R, ‖a j‖ ^ 2 * ‖a j‖ ^ 2 := Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ j : R, A_max ^ 2 * ‖a j‖ ^ 2 := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (a j)]) (ha_max j)) (sq_nonneg _)
        _ ≤ A_max ^ 2 * S_a := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left ha_l2 (sq_nonneg _)
    have hcs := Traces.real_sum_mul_sq_le (Finset.univ : Finset R) (fun j => F_row j) (fun j => ‖a j‖ ^ 2)
    rw [show (∑ j : R, (‖a j‖ ^ 2) ^ 2) = ∑ j : R, ‖a j‖ ^ 4 from Finset.sum_congr rfl fun _ _ => by ring] at hcs
    have hsq_le : (∑ j : R, F_row j * ‖a j‖ ^ 2) ^ 2 ≤ (A_max * Real.sqrt H * Real.sqrt S_a) ^ 2 := by
      rw [show (A_max * Real.sqrt H * Real.sqrt S_a) ^ 2 = H * (A_max ^ 2 * S_a) by
        rw [mul_pow, mul_pow, Real.sq_sqrt hH, Real.sq_sqrt hSa]; ring]
      exact hcs.trans (mul_le_mul hF2 ha4 (Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 4) hH)
    nlinarith [show 0 ≤ A_max * Real.sqrt H * Real.sqrt S_a by positivity]
  calc ∑ j : R, F_row j * ‖a j + b j‖ ^ 2
      ≤ ∑ j : R, F_row j * (2 * ‖a j‖ ^ 2 + 2 * ‖b j‖ ^ 2) := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsplit j) (hF_nn j)
    _ = 2 * (∑ j : R, F_row j * ‖a j‖ ^ 2) + 2 * (∑ j : R, F_row j * ‖b j‖ ^ 2) := by
        simp_rw [show ∀ j : R, F_row j * (2 * ‖a j‖ ^ 2 + 2 * ‖b j‖ ^ 2) = 2 * (F_row j * ‖a j‖ ^ 2) + 2 * (F_row j * ‖b j‖ ^ 2) by intro; ring,
          Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * C_F * B_max ^ 2 + 2 * A_max * Real.sqrt H * Real.sqrt S_a := by linarith

/-- **Simultaneous Multi-Block Cross-Talk Bound**:
When `K` well-separated groups `a ∈ S` are committed simultaneously, if every row `i` is near at
most ONE group `a₀ ∈ S` (with local bound `M_near`) and all remote groups contribute summable
exponentially small cross-talk `∑_{a ∈ S, a ≠ a₀} tail(i, a) ≤ ε_tail`, then the combined
multi-block perturbation at every row is bounded by `M_near + ε_tail`, independent of `|S|`. -/
theorem simultaneous_multiblock_crosstalk_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (contrib : ι → ℝ) {M_near ε_tail : ℝ}
    (hM : 0 ≤ M_near)
    (hnear_or_remote :
      (∃ a₀ ∈ S, contrib a₀ ≤ M_near ∧ ∑ a ∈ S.erase a₀, contrib a ≤ ε_tail) ∨
      (∑ a ∈ S, contrib a ≤ ε_tail)) :
    ∑ a ∈ S, contrib a ≤ M_near + ε_tail := by
  rcases hnear_or_remote with ⟨a₀, ha₀, hloc, hrem⟩ | hall
  · rw [← Finset.add_sum_erase S contrib ha₀]
    linarith
  · linarith

end SurvivorBounds

end SimultaneousCommitSurvivors

/-!
================================================================================
## Section 6: Discrete Cube Poincaré, Grid-Cube Mean Extension & Simultaneous Real Form Comparison

================================================================================
-/

section PoincareAndFormComparison

/-! ### 6A. Exact Finite Variance Identity, 1D/3D Discrete Cube Poincaré & Subcube Mean Comparison -/

section DiscretePoincare

/-- Exact finite complex variance identity:
`2 N ∑_x ‖f x - f̄‖² = ∑_{x, y} ‖f x - f y‖²` for any nonempty finite index set. -/
theorem sum_norm_sub_mean_sq_eq {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℂ) :
    let N : ℝ := (Fintype.card ι : ℝ)
    let fbar : ℂ := ((N⁻¹ : ℝ) : ℂ) * ∑ x : ι, f x
    2 * N * ∑ x : ι, ‖f x - fbar‖ ^ 2 = ∑ x : ι, ∑ y : ι, ‖f x - f y‖ ^ 2 := by
  intro N fbar
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hNne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  have hsum_zero : ∑ y : ι, (f y - fbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [fbar, N]
    rw [← Complex.ofReal_natCast, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hNpos.ne',
      Complex.ofReal_one, one_mul, sub_self]
  have hexp : ∀ x y : ι,
      ‖f x - f y‖ ^ 2 =
        ‖f x - fbar‖ ^ 2 + ‖f y - fbar‖ ^ 2 - 2 * (star (f x - fbar) * (f y - fbar)).re := by
    intro x y
    have hdiff : f x - f y = (f x - fbar) - (f y - fbar) := by ring
    rw [hdiff, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    have hre : ((f x - fbar) * starRingEnd ℂ (f y - fbar)).re =
        (star (f x - fbar) * (f y - fbar)).re := by
      rw [← Complex.conj_re ((f x - fbar) * starRingEnd ℂ (f y - fbar))]
      simp [RCLike.star_def, mul_comm]
    linarith
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ x : ι, ∑ _y : ι, ‖f x - fbar‖ ^ 2 = N * ∑ x : ι, ‖f x - fbar‖ ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, N]
  have h2 : ∑ _x : ι, ∑ y : ι, ‖f y - fbar‖ ^ 2 = N * ∑ x : ι, ‖f x - fbar‖ ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, N]
  have hcross : ∑ x : ι, ∑ y : ι, (star (f x - fbar) * (f y - fbar)).re = 0 := by
    have h1c : ∑ x : ι, ∑ y : ι, (star (f x - fbar) * (f y - fbar)).re =
        (∑ x : ι, ∑ y : ι, star (f x - fbar) * (f y - fbar)).re := by
      simp [Complex.re_sum]
    rw [h1c]
    have h2c : ∑ x : ι, ∑ y : ι, star (f x - fbar) * (f y - fbar) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [← Finset.mul_sum, hsum_zero, mul_zero]
    rw [h2c, Complex.zero_re]
  rw [h1, h2, hcross]
  ring

/-- 1D discrete gradient squared norm on `Fin R`. -/
def grad1D {R : ℕ} (g : Fin R → ℂ) : ℝ :=
  ∑ i : Fin (R - 1), ‖g ⟨i.1 + 1, by omega⟩ - g ⟨i.1, by omega⟩‖ ^ 2

/-- Pairwise telescoping Cauchy–Schwarz bound on `Fin R`: `‖g a - g b‖² ≤ R · grad1D g`. -/
lemma interval_pair_diff_sq_le {R : ℕ} (hR : 1 ≤ R) (g : Fin R → ℂ) (a b : Fin R) :
    ‖g a - g b‖ ^ 2 ≤ (R : ℝ) * grad1D g := by
  let step : ℕ → ℂ := fun j => if h : j + 1 < R then g ⟨j + 1, h⟩ - g ⟨j, by omega⟩ else 0
  have htel : ∀ n (hn : n < R), g ⟨n, hn⟩ - g ⟨0, hR⟩ = ∑ j ∈ Finset.range n, step j := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ← ih (by omega)]
      simp only [step, hk, ↓reduceDIte]
      ring
  have hord : ∀ u v : Fin R, u.1 ≤ v.1 → ‖g v - g u‖ ^ 2 ≤ (R : ℝ) * grad1D g := by
    intro u v huv
    have hdiff : g v - g u = ∑ j ∈ Finset.Ico u.1 v.1, step j := by
      have h1 := htel v.1 v.2
      have h2 := htel u.1 u.2
      rw [Finset.sum_Ico_eq_sub _ huv, ← h1, ← h2]
      ring
    have htri : ‖g v - g u‖ ≤ ∑ j ∈ Finset.Ico u.1 v.1, ‖step j‖ := by
      rw [hdiff]; exact norm_sum_le _ _
    have hcs := Traces.real_sum_mul_sq_le (Finset.Ico u.1 v.1) (fun _ => (1 : ℝ)) (fun j => ‖step j‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsub : Finset.Ico u.1 v.1 ⊆ Finset.range (R - 1) := by
      intro j hj
      have hmem := Finset.mem_Ico.mp hj
      exact Finset.mem_range.mpr (by omega)
    have hcard_le : ((Finset.Ico u.1 v.1).card : ℝ) ≤ (R : ℝ) := by
      have : (Finset.Ico u.1 v.1).card ≤ R := by rw [Nat.card_Ico]; omega
      exact_mod_cast this
    have hgrad_eq : ∑ j ∈ Finset.range (R - 1), ‖step j‖ ^ 2 = grad1D g := by
      unfold grad1D
      rw [← Fin.sum_univ_eq_sum_range (fun j => ‖step j‖ ^ 2) (R - 1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.1 + 1 < R := by omega
      simp [step, hi]
    have hsum_le : ∑ j ∈ Finset.Ico u.1 v.1, ‖step j‖ ^ 2 ≤ grad1D g := by
      rw [← hgrad_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hgrad_nn : 0 ≤ grad1D g := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq := sq_le_sq' (by linarith [norm_nonneg (g v - g u), Finset.sum_nonneg fun j (_ : j ∈ Finset.Ico u.1 v.1) => norm_nonneg (step j)]) htri
    exact hsq.trans (hcs.trans (mul_le_mul hcard_le hsum_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg R)))
  rcases le_total a.1 b.1 with h | h
  · rw [norm_sub_rev]; exact hord a b h
  · exact hord b a h

/-- **1D Discrete Interval Poincaré Inequality**:
`∑_{x : Fin R} ‖g x - ḡ‖² ≤ R² · grad1D g`. -/
theorem interval_poincare_1d {R : ℕ} (hR : 1 ≤ R) (g : Fin R → ℂ) :
    let gbar : ℂ := (((R : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : Fin R, g x
    ∑ x : Fin R, ‖g x - gbar‖ ^ 2 ≤ (R : ℝ) ^ 2 * grad1D g := by
  intro gbar
  have hne : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have hvar := sum_norm_sub_mean_sq_eq g
  simp only [Fintype.card_fin] at hvar
  have hbound : ∑ x : Fin R, ∑ y : Fin R, ‖g x - g y‖ ^ 2 ≤ (R : ℝ) ^ 3 * grad1D g := by
    calc
      ∑ x : Fin R, ∑ y : Fin R, ‖g x - g y‖ ^ 2
          ≤ ∑ _x : Fin R, ∑ _y : Fin R, (R : ℝ) * grad1D g :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => interval_pair_diff_sq_le hR g x y
      _ = (R : ℝ) ^ 3 * grad1D g := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hgrad_nn : 0 ≤ grad1D g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : 2 * (R : ℝ) * ∑ x : Fin R, ‖g x - gbar‖ ^ 2 ≤ (R : ℝ) ^ 3 * grad1D g := by
    dsimp only [gbar]; linarith
  have h2 : (R : ℝ) ^ 3 * grad1D g ≤ 2 * (R : ℝ) * ((R : ℝ) ^ 2 * grad1D g) := by
    have hnn : 0 ≤ (R : ℝ) ^ 3 * grad1D g := mul_nonneg (pow_nonneg (Nat.cast_nonneg R) 3) hgrad_nn
    linarith
  exact le_of_mul_le_mul_left (h1.trans h2) (by linarith : (0 : ℝ) < 2 * (R : ℝ))

/-- Discrete 3D cube `Fin 3 → Fin R` of side `R`. -/
abbrev Cube3D (R : ℕ) := Fin 3 → Fin R

/-- Equivalence between `Cube3D R` and `Fin R × Fin R × Fin R`. -/
private def cube3DEquiv (R : ℕ) : Cube3D R ≃ Fin R × Fin R × Fin R where
  toFun x := (x 0, x 1, x 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv x := by funext d; fin_cases d <;> rfl
  right_inv p := by rfl

/-- Lattice mean of `v` over the 3D cube `Cube3D R`. -/
def cubeMean {R : ℕ} (v : Cube3D R → ℂ) : ℂ :=
  ((((R ^ 3 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : Cube3D R, v x

/-- Discrete 3D gradient squared norm `‖∇v‖_{2, Q}²` counting each positive internal edge once. -/
def cubeGradSq {R : ℕ} (v : Cube3D R → ℂ) : ℝ :=
  (∑ y₁ : Fin R, ∑ y₂ : Fin R, grad1D (fun t => v ![t, y₁, y₂])) +
  (∑ y₀ : Fin R, ∑ y₂ : Fin R, grad1D (fun t => v ![y₀, t, y₂])) +
  (∑ y₀ : Fin R, ∑ y₁ : Fin R, grad1D (fun t => v ![y₀, y₁, t]))

/-- **3D Discrete Cube Poincaré Inequality**:
For every side `R ≥ 1` and `v : Cube3D R → ℂ`,
`∑_{x ∈ Q} ‖v x - v_Q‖² ≤ 3 R² ‖∇v‖_{2, Q}²`. -/
theorem cube_poincare_3d {R : ℕ} (hR : 1 ≤ R) (v : Cube3D R → ℂ) :
    ∑ x : Cube3D R, ‖v x - cubeMean v‖ ^ 2 ≤ 3 * (R : ℝ) ^ 2 * cubeGradSq v := by
  have hne : Nonempty (Cube3D R) := ⟨fun _ => ⟨0, hR⟩⟩
  have hvar := sum_norm_sub_mean_sq_eq v; dsimp only at hvar
  rw [show Fintype.card (Cube3D R) = R ^ 3 by simp] at hvar
  change 2 * ((R ^ 3 : ℕ) : ℝ) * ∑ x : Cube3D R, ‖v x - cubeMean v‖ ^ 2 = ∑ x, ∑ y, ‖v x - v y‖ ^ 2 at hvar
  have htel3 : ∀ x y : Cube3D R, ‖v x - v y‖ ^ 2 ≤
      3 * (‖v ![x 0, x 1, x 2] - v ![y 0, x 1, x 2]‖ ^ 2 +
           ‖v ![y 0, x 1, x 2] - v ![y 0, y 1, x 2]‖ ^ 2 +
           ‖v ![y 0, y 1, x 2] - v ![y 0, y 1, y 2]‖ ^ 2) := fun x y => by
    let a := v ![x 0, x 1, x 2] - v ![y 0, x 1, x 2]
    let b := v ![y 0, x 1, x 2] - v ![y 0, y 1, x 2]
    let c := v ![y 0, y 1, x 2] - v ![y 0, y 1, y 2]
    have hsum : v x - v y = a + b + c := by
      conv_lhs => rw [← (cube3DEquiv R).left_inv x, ← (cube3DEquiv R).left_inv y]
      change v ![x 0, x 1, x 2] - v ![y 0, y 1, y 2] = a + b + c; dsimp only [a, b, c]; ring
    have htri : ‖v x - v y‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
      rw [hsum]; exact (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
    have hsq := sq_le_sq' (by linarith [norm_nonneg (v x - v y), norm_nonneg a, norm_nonneg b, norm_nonneg c]) htri
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
  have hpair_sum : ∀ f : Cube3D R → Cube3D R → ℝ,
      ∑ x : Cube3D R, ∑ y : Cube3D R, f x y =
        ∑ x₀ : Fin R, ∑ x₁ : Fin R, ∑ x₂ : Fin R, ∑ y₀ : Fin R, ∑ y₁ : Fin R, ∑ y₂ : Fin R,
          f ![x₀, x₁, x₂] ![y₀, y₁, y₂] := fun f => by
    rw [Fintype.sum_equiv (cube3DEquiv R) _ (fun p => ∑ y : Cube3D R, f ![p.1, p.2.1, p.2.2] y)
      (fun x => by change ∑ y, f x y = ∑ y, f ![x 0, x 1, x 2] y; rw [show ![x 0, x 1, x 2] = x from (cube3DEquiv R).left_inv x])]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Fintype.sum_equiv (cube3DEquiv R) _ (fun q => f ![x₀, x₁, x₂] ![q.1, q.2.1, q.2.2])
      (fun y => by change f ![x₀, x₁, x₂] y = f ![x₀, x₁, x₂] ![y 0, y 1, y 2]; rw [show ![y 0, y 1, y 2] = y from (cube3DEquiv R).left_inv y])]
    simp [Fintype.sum_prod_type]
  have hd0 : ∑ x : Cube3D R, ∑ y : Cube3D R, ‖v ![x 0, x 1, x 2] - v ![y 0, x 1, x 2]‖ ^ 2 ≤
      (R : ℝ) ^ 5 * ∑ y₁ : Fin R, ∑ y₂ : Fin R, grad1D (fun t => v ![t, y₁, y₂]) := by
    rw [hpair_sum]
    calc _ ≤ ∑ _x₀ : Fin R, ∑ x₁ : Fin R, ∑ x₂ : Fin R, ∑ _y₀ : Fin R, ∑ _y₁ : Fin R, ∑ _y₂ : Fin R,
          (R : ℝ) * grad1D (fun t => v ![t, x₁, x₂]) :=
        Finset.sum_le_sum fun x₀ _ => Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ =>
          Finset.sum_le_sum fun y₀ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            interval_pair_diff_sq_le hR (fun t => v ![t, x₁, x₂]) x₀ y₀
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
  have hd1 : ∑ x : Cube3D R, ∑ y : Cube3D R, ‖v ![y 0, x 1, x 2] - v ![y 0, y 1, x 2]‖ ^ 2 ≤
      (R : ℝ) ^ 5 * ∑ y₀ : Fin R, ∑ y₂ : Fin R, grad1D (fun t => v ![y₀, t, y₂]) := by
    rw [hpair_sum]
    calc _ ≤ ∑ _x₀ : Fin R, ∑ _x₁ : Fin R, ∑ x₂ : Fin R, ∑ y₀ : Fin R, ∑ _y₁ : Fin R, ∑ _y₂ : Fin R,
          (R : ℝ) * grad1D (fun t => v ![y₀, t, x₂]) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ =>
          Finset.sum_le_sum fun y₀ _ => Finset.sum_le_sum fun y₁ _ => Finset.sum_le_sum fun _ _ =>
            interval_pair_diff_sq_le hR (fun t => v ![y₀, t, x₂]) x₁ y₁
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; rw [Finset.sum_comm]; ring
  have hd2 : ∑ x : Cube3D R, ∑ y : Cube3D R, ‖v ![y 0, y 1, x 2] - v ![y 0, y 1, y 2]‖ ^ 2 ≤
      (R : ℝ) ^ 5 * ∑ y₀ : Fin R, ∑ y₁ : Fin R, grad1D (fun t => v ![y₀, y₁, t]) := by
    rw [hpair_sum]
    calc _ ≤ ∑ _x₀ : Fin R, ∑ _x₁ : Fin R, ∑ _x₂ : Fin R, ∑ y₀ : Fin R, ∑ y₁ : Fin R, ∑ _y₂ : Fin R,
          (R : ℝ) * grad1D (fun t => v ![y₀, y₁, t]) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun x₂ _ =>
          Finset.sum_le_sum fun y₀ _ => Finset.sum_le_sum fun y₁ _ => Finset.sum_le_sum fun y₂ _ =>
            interval_pair_diff_sq_le hR (fun t => v ![y₀, y₁, t]) x₂ y₂
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
  have hsum_all : ∑ x : Cube3D R, ∑ y : Cube3D R, ‖v x - v y‖ ^ 2 ≤ 3 * (R : ℝ) ^ 5 * cubeGradSq v := by
    calc ∑ x : Cube3D R, ∑ y : Cube3D R, ‖v x - v y‖ ^ 2
        ≤ ∑ x : Cube3D R, ∑ y : Cube3D R, 3 * (‖v ![x 0, x 1, x 2] - v ![y 0, x 1, x 2]‖ ^ 2 +
            ‖v ![y 0, x 1, x 2] - v ![y 0, y 1, x 2]‖ ^ 2 + ‖v ![y 0, y 1, x 2] - v ![y 0, y 1, y 2]‖ ^ 2) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => htel3 x y
      _ = 3 * ((∑ x : Cube3D R, ∑ y : Cube3D R, ‖v ![x 0, x 1, x 2] - v ![y 0, x 1, x 2]‖ ^ 2) +
               (∑ x : Cube3D R, ∑ y : Cube3D R, ‖v ![y 0, x 1, x 2] - v ![y 0, y 1, x 2]‖ ^ 2) +
               (∑ x : Cube3D R, ∑ y : Cube3D R, ‖v ![y 0, y 1, x 2] - v ![y 0, y 1, y 2]‖ ^ 2)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 3 * (R : ℝ) ^ 5 * cubeGradSq v := by unfold cubeGradSq; linarith
  have hRpos : (0 : ℝ) < (R : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hR) 3
  have hgrad_nn : 0 ≤ cubeGradSq v := by
    unfold cubeGradSq grad1D
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;>
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [show (((R ^ 3 : ℕ) : ℝ)) = (R : ℝ) ^ 3 by push_cast; ring] at hvar
  nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg R) 5) hgrad_nn]

/-- **Subcube Mean Comparison via 3D Poincaré & Volume Division**:
`‖v_{Q_sub} - v_Q‖² ≤ (3 R² / |Q_sub|) · ‖∇v‖_{2, Q}²` (`O(t⁴ ‖∇v‖²)` when `R ≍ t⁻⁴`!). -/
theorem subcube_mean_diff_sq_le {R : ℕ} (hR : 1 ≤ R) (v : Cube3D R → ℂ)
    (Q_sub : Finset (Cube3D R)) (hQ : Q_sub.Nonempty) :
    let subMean : ℂ := (((Q_sub.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x ∈ Q_sub, v x
    ‖subMean - cubeMean v‖ ^ 2 ≤ (3 * (R : ℝ) ^ 2 / (Q_sub.card : ℝ)) * cubeGradSq v := by
  intro subMean
  have hcard_pos : (0 : ℝ) < (Q_sub.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hQ)
  have hdiff : subMean - cubeMean v = (((Q_sub.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x ∈ Q_sub, (v x - cubeMean v) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]; dsimp only [subMean]; congr 1
    rw [← Complex.ofReal_natCast, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hcard_pos.ne', Complex.ofReal_one, one_mul]
  have hjensen : ‖subMean - cubeMean v‖ ^ 2 ≤ (Q_sub.card : ℝ)⁻¹ * ∑ x ∈ Q_sub, ‖v x - cubeMean v‖ ^ 2 := by
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hcard_pos.le), mul_pow]
    have hcs := Traces.real_sum_mul_sq_le Q_sub (fun _ => (1 : ℝ)) (fun x => ‖v x - cubeMean v‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsum_nn : 0 ≤ ∑ x ∈ Q_sub, ‖v x - cubeMean v‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hsq := sq_le_sq' (by linarith [norm_nonneg (∑ x ∈ Q_sub, (v x - cubeMean v))]) (norm_sum_le _ _)
    calc (Q_sub.card : ℝ)⁻¹ ^ 2 * ‖∑ x ∈ Q_sub, (v x - cubeMean v)‖ ^ 2
        ≤ (Q_sub.card : ℝ)⁻¹ ^ 2 * ((Q_sub.card : ℝ) * ∑ x ∈ Q_sub, ‖v x - cubeMean v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq.trans hcs) (sq_nonneg _)
      _ = (Q_sub.card : ℝ)⁻¹ * ∑ x ∈ Q_sub, ‖v x - cubeMean v‖ ^ 2 := by field_simp [hcard_pos.ne']
  have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Q_sub)
    (fun (x : Cube3D R) _ _ => sq_nonneg ‖v x - cubeMean v‖)
  calc ‖subMean - cubeMean v‖ ^ 2
      ≤ (Q_sub.card : ℝ)⁻¹ * (3 * (R : ℝ) ^ 2 * cubeGradSq v) :=
        hjensen.trans (mul_le_mul_of_nonneg_left (hsub_le.trans (cube_poincare_3d hR v)) (inv_nonneg.mpr hcard_pos.le))
    _ = (3 * (R : ℝ) ^ 2 / (Q_sub.card : ℝ)) * cubeGradSq v := by ring

end DiscretePoincare

/-! ### 6B. Variational Schur Trace, Grid-Cube Mean Extension, Real Form Comparison & Trace Duality -/

section SimultaneousFormComparison

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Complex Dirichlet energy `D(g) = (1/2) ∑_{i, j} w_{ij} ‖g_i - g_j‖²`. -/
def dirichletFormC (w : Ω → Ω → ℝ) (g : Ω → ℂ) : ℝ :=
  (1 / 2) * ∑ i : Ω, ∑ j : Ω, w i j * ‖g i - g j‖ ^ 2

/-- Surviving-edge Dirichlet energy `D_surv(f) = (1/2) ∑_{i, j ∈ R} w_{ij} ‖f_i - f_j‖²`. -/
def survFormC (R : Finset Ω) (w : Ω → Ω → ℝ) (f : Ω → ℂ) : ℝ :=
  (1 / 2) * ∑ i ∈ R, ∑ j ∈ R, w i j * ‖f i - f j‖ ^ 2

/-- Incident-edge energy on all edges with at least one deleted endpoint (`∉ R`). -/
def incidentFormC (R : Finset Ω) (w : Ω → Ω → ℝ) (g : Ω → ℂ) : ℝ :=
  (1 / 2) * ∑ i : Ω, ∑ j : Ω, if i ∈ R ∧ j ∈ R then 0 else w i j * ‖g i - g j‖ ^ 2

/-- Exact variational Schur trace `D_tr(f) = inf { D(g) : g|_R = f }`. -/
def traceFormC (R : Finset Ω) (w : Ω → Ω → ℝ) (f : Ω → ℂ) : ℝ :=
  sInf { y : ℝ | ∃ g : Ω → ℂ, (∀ i ∈ R, g i = f i) ∧ y = dirichletFormC w g }

/-- **Grid-Cube Mean Extension**:
keeps `f` on surviving sites `R`, and sets every deleted site `i ∉ R` to the grid-cube mean
`delMean i` of the lattice part `v`. -/
def gridCubeMeanExtension (R : Finset Ω) (delMean f : Ω → ℂ) : Ω → ℂ :=
  fun i => if i ∈ R then f i else delMean i

omit [DecidableEq Ω] in
lemma dirichletFormC_nonneg {w : Ω → Ω → ℝ} (hw : ∀ i j, 0 ≤ w i j) (g : Ω → ℂ) :
    0 ≤ dirichletFormC w g :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw i j) (sq_nonneg _))

omit [Fintype Ω] [DecidableEq Ω] in
lemma survFormC_nonneg (R : Finset Ω) {w : Ω → Ω → ℝ} (hw : ∀ i j, 0 ≤ w i j) (f : Ω → ℂ) :
    0 ≤ survFormC R w f :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw i j) (sq_nonneg _))

lemma dirichletFormC_eq_surv_add_incident (R : Finset Ω) (w : Ω → Ω → ℝ) (g : Ω → ℂ) :
    dirichletFormC w g = survFormC R w g + incidentFormC R w g := by
  unfold dirichletFormC survFormC incidentFormC
  rw [← mul_add]
  congr 1
  have hsurv : ∑ i ∈ R, ∑ j ∈ R, w i j * ‖g i - g j‖ ^ 2 =
      ∑ i : Ω, ∑ j : Ω, if i ∈ R ∧ j ∈ R then w i j * ‖g i - g j‖ ^ 2 else 0 := by
    have hinner : ∀ i : Ω,
        (∑ j : Ω, if i ∈ R ∧ j ∈ R then w i j * ‖g i - g j‖ ^ 2 else 0) =
          if i ∈ R then ∑ j ∈ R, w i j * ‖g i - g j‖ ^ 2 else 0 := by
      intro i
      by_cases hi : i ∈ R
      · simp only [hi, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      · simp [hi]
    simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsurv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i ∈ R ∧ j ∈ R <;> simp [h]

omit [Fintype Ω] [DecidableEq Ω] in
lemma survFormC_congr_on_R (R : Finset Ω) (w : Ω → Ω → ℝ) {f g : Ω → ℂ}
    (hfg : ∀ i ∈ R, g i = f i) :
    survFormC R w g = survFormC R w f := by
  unfold survFormC
  congr 1
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
    rw [hfg i hi, hfg j hj]

/-- Nonnegativity of trace excess: `D_surv(f) ≤ D_tr(f)`. -/
theorem survFormC_le_traceFormC (R : Finset Ω) {w : Ω → Ω → ℝ} (hw : ∀ i j, 0 ≤ w i j) (f : Ω → ℂ) :
    survFormC R w f ≤ traceFormC R w f := by
  unfold traceFormC
  refine le_csInf ⟨dirichletFormC w f, f, fun _ _ => rfl, rfl⟩ ?_
  rintro y ⟨g, hgf, rfl⟩
  rw [dirichletFormC_eq_surv_add_incident R w g, survFormC_congr_on_R R w hgf]
  have hinc : 0 ≤ incidentFormC R w g :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hw i j) (sq_nonneg _))
  linarith

omit [DecidableEq Ω] in
/-- Variational upper bound: `D_tr(f) ≤ D(g)` for ANY extension `g` agreeing with `f` on `R`. -/
theorem traceFormC_le_of_extension (R : Finset Ω) {w : Ω → Ω → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (f g : Ω → ℂ) (hgf : ∀ i ∈ R, g i = f i) :
    traceFormC R w f ≤ dirichletFormC w g := by
  unfold traceFormC
  refine csInf_le ⟨0, ?_⟩ ⟨g, hgf, rfl⟩
  rintro y ⟨h, _, rfl⟩
  exact dirichletFormC_nonneg hw h

/-- **Grid-Cube Mean Extension Trace Excess Bound**:
`0 ≤ D_tr(f) - D_surv(f) ≤ incidentFormC R w (gridCubeMeanExtension R delMean f)`. -/
theorem traceFormC_sub_survFormC_le_gridCubeMean (R : Finset Ω) {w : Ω → Ω → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (delMean f : Ω → ℂ) :
    0 ≤ traceFormC R w f - survFormC R w f ∧
      traceFormC R w f - survFormC R w f ≤
        incidentFormC R w (gridCubeMeanExtension R delMean f) := by
  have hlo := survFormC_le_traceFormC R hw f
  have hagree : ∀ i ∈ R, gridCubeMeanExtension R delMean f i = f i := fun i hi => by
    simp [gridCubeMeanExtension, hi]
  have hhi := traceFormC_le_of_extension R hw f (gridCubeMeanExtension R delMean f) hagree
  rw [dirichletFormC_eq_surv_add_incident, survFormC_congr_on_R R w hagree] at hhi
  exact ⟨by linarith, by linarith⟩

omit [Fintype Ω] [DecidableEq Ω] in
/-- **Surviving-Edge Cauchy–Schwarz Difference Bound**:
For unchanged positive site weights `p ≥ 0` and physical matrices `h₀, h₁`,
`|D₁(f) - D_surv(f)| ≤ 2 √(E_dh(f)) √(D_surv(f)) + E_dh(f)`. -/
theorem survFormC_diff_le_cauchy_schwarz (R : Finset Ω) (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h₀ h₁ : Matrix Ω Ω ℂ) (f : Ω → ℂ) :
    let w₀ : Ω → Ω → ℝ := fun i j => p i * p j * ‖h₀ i j‖ ^ 2
    let w₁ : Ω → Ω → ℝ := fun i j => p i * p j * ‖h₁ i j‖ ^ 2
    let w_dh : Ω → Ω → ℝ := fun i j => p i * p j * ‖h₁ i j - h₀ i j‖ ^ 2
    |survFormC R w₁ f - survFormC R w₀ f| ≤
      2 * Real.sqrt (survFormC R w_dh f) * Real.sqrt (survFormC R w₀ f) + survFormC R w_dh f := by
  intro w₀ w₁ w_dh
  let A : Ω × Ω → ℝ := fun q => Real.sqrt ((1 / 2) * p q.1 * p q.2) * ‖h₁ q.1 q.2 - h₀ q.1 q.2‖ * ‖f q.1 - f q.2‖
  let B : Ω × Ω → ℝ := fun q => Real.sqrt ((1 / 2) * p q.1 * p q.2) * ‖h₀ q.1 q.2‖ * ‖f q.1 - f q.2‖
  have hpt : ∀ i j : Ω, |‖h₁ i j‖ ^ 2 - ‖h₀ i j‖ ^ 2| ≤ 2 * ‖h₁ i j - h₀ i j‖ * ‖h₀ i j‖ + ‖h₁ i j - h₀ i j‖ ^ 2 := fun i j => by
    have hfac : |‖h₁ i j‖ ^ 2 - ‖h₀ i j‖ ^ 2| = |‖h₁ i j‖ - ‖h₀ i j‖| * (‖h₁ i j‖ + ‖h₀ i j‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    have hmul := mul_le_mul (abs_norm_sub_norm_le (h₁ i j) (h₀ i j))
      (by linarith [norm_sub_norm_le (h₁ i j) (h₀ i j)] : ‖h₁ i j‖ + ‖h₀ i j‖ ≤ 2 * ‖h₀ i j‖ + ‖h₁ i j - h₀ i j‖)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    linarith
  have hsub : survFormC R w₁ f - survFormC R w₀ f =
      ∑ i ∈ R, ∑ j ∈ R, (1 / 2) * p i * p j * (‖h₁ i j‖ ^ 2 - ‖h₀ i j‖ ^ 2) * ‖f i - f j‖ ^ 2 := by
    unfold survFormC; rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by dsimp only [w₁, w₀]; ring
  have habs_le : |survFormC R w₁ f - survFormC R w₀ f| ≤ (∑ i ∈ R, ∑ j ∈ R, A (i, j) * B (i, j)) * 2 + survFormC R w_dh f := by
    rw [hsub]
    calc |∑ i ∈ R, ∑ j ∈ R, (1 / 2) * p i * p j * (‖h₁ i j‖ ^ 2 - ‖h₀ i j‖ ^ 2) * ‖f i - f j‖ ^ 2|
        ≤ ∑ i ∈ R, ∑ j ∈ R, |(1 / 2) * p i * p j * (‖h₁ i j‖ ^ 2 - ‖h₀ i j‖ ^ 2) * ‖f i - f j‖ ^ 2| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i ∈ R, ∑ j ∈ R, (2 * (A (i, j) * B (i, j)) + (1 / 2) * (w_dh i j * ‖f i - f j‖ ^ 2)) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hnn : 0 ≤ (1 / 2 : ℝ) * p i * p j := mul_nonneg (mul_nonneg (by norm_num) (hp i)) (hp j)
          have hsq : Real.sqrt ((1 / 2) * p i * p j) * Real.sqrt ((1 / 2) * p i * p j) = (1 / 2) * p i * p j := Real.mul_self_sqrt hnn
          rw [show (1 / 2) * p i * p j * (‖h₁ i j‖ ^ 2 - ‖h₀ i j‖ ^ 2) * ‖f i - f j‖ ^ 2 =
              ((1 / 2) * p i * p j * ‖f i - f j‖ ^ 2) * (‖h₁ i j‖ ^ 2 - ‖h₀ i j‖ ^ 2) by ring,
            abs_mul, abs_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
          have hle := mul_le_mul_of_nonneg_left (hpt i j) (mul_nonneg hnn (sq_nonneg ‖f i - f j‖))
          have hrhs : 2 * (A (i, j) * B (i, j)) + (1 / 2) * (w_dh i j * ‖f i - f j‖ ^ 2) =
              ((1 / 2) * p i * p j * ‖f i - f j‖ ^ 2) * (2 * ‖h₁ i j - h₀ i j‖ * ‖h₀ i j‖ + ‖h₁ i j - h₀ i j‖ ^ 2) := by
            dsimp only [A, B, w_dh]
            calc _ = 2 * ((Real.sqrt ((1 / 2) * p i * p j) * Real.sqrt ((1 / 2) * p i * p j)) *
                      ‖h₁ i j - h₀ i j‖ * ‖h₀ i j‖ * ‖f i - f j‖ ^ 2) + (1 / 2) * (p i * p j * ‖h₁ i j - h₀ i j‖ ^ 2 * ‖f i - f j‖ ^ 2) := by ring
              _ = _ := by rw [hsq]; ring
          linarith
      _ = (∑ i ∈ R, ∑ j ∈ R, A (i, j) * B (i, j)) * 2 + survFormC R w_dh f := by
          unfold survFormC; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hsumSq : ∀ (g : Matrix Ω Ω ℂ) (F : Ω × Ω → ℝ),
      (∀ q, F q = Real.sqrt ((1 / 2) * p q.1 * p q.2) * ‖g q.1 q.2‖ * ‖f q.1 - f q.2‖) →
      ∑ q ∈ R ×ˢ R, F q ^ 2 = survFormC R (fun i j => p i * p j * ‖g i j‖ ^ 2) f := fun g F hF => by
    rw [Finset.sum_product]; unfold survFormC; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; rw [hF (i, j)]
    have hnn : 0 ≤ (1 / 2 : ℝ) * p i * p j := mul_nonneg (mul_nonneg (by norm_num) (hp i)) (hp j)
    rw [mul_pow, mul_pow, Real.sq_sqrt hnn]; ring
  have hcs := Traces.real_sum_mul_sq_le (R ×ˢ R) A B
  rw [hsumSq (h₁ - h₀) A (fun _ => rfl), hsumSq h₀ B (fun _ => rfl)] at hcs
  have hcs_cross : ∑ i ∈ R, ∑ j ∈ R, A (i, j) * B (i, j) ≤ Real.sqrt (survFormC R w_dh f) * Real.sqrt (survFormC R w₀ f) := by
    have hnnA : 0 ≤ survFormC R w_dh f := survFormC_nonneg R (fun i j => mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg _)) f
    rw [(Finset.sum_product (s := R) (t := R) (f := fun q => A q * B q)).symm, ← Real.sqrt_mul hnnA]
    exact Real.le_sqrt_of_sq_le hcs
  linarith

/-- **Simultaneous Multi-Block Real Form Comparison**:
Compares ALL committed deletions simultaneously against the single Schur trace `D_tr = traceFormC R w₀`
without iterating pivot inverses. -/
theorem simultaneous_real_form_comparison (R : Finset Ω) (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h₀ h₁ : Matrix Ω Ω ℂ) (delMean f : Ω → ℂ) {E_b ε₃ ε₄ C_b C_tr : ℝ}
    (hEb : 0 ≤ E_b) (hε₃ : 0 ≤ ε₃) (hε₄ : 0 ≤ ε₄) (hCb : 0 ≤ C_b)
    (heq3 : survFormC R (fun i j => p i * p j * ‖h₁ i j - h₀ i j‖ ^ 2) f ≤ ε₃ * E_b)
    (heq4 : incidentFormC R (fun i j => p i * p j * ‖h₀ i j‖ ^ 2)
      (gridCubeMeanExtension R delMean f) ≤ ε₄ * E_b)
    (hbroad_hi : traceFormC R (fun i j => p i * p j * ‖h₀ i j‖ ^ 2) f ≤ C_b * E_b)
    (hbroad_lo : E_b ≤ C_tr * traceFormC R (fun i j => p i * p j * ‖h₀ i j‖ ^ 2) f) :
    let w₀ : Ω → Ω → ℝ := fun i j => p i * p j * ‖h₀ i j‖ ^ 2
    let w₁ : Ω → Ω → ℝ := fun i j => p i * p j * ‖h₁ i j‖ ^ 2
    |survFormC R w₁ f - traceFormC R w₀ f| ≤ (2 * Real.sqrt (ε₃ * C_b) + ε₃ + ε₄) * E_b ∧
      |survFormC R w₁ f - traceFormC R w₀ f| ≤
        ((2 * Real.sqrt (ε₃ * C_b) + ε₃ + ε₄) * C_tr) * traceFormC R w₀ f := by
  intro w₀ w₁
  have hw₀ : ∀ i j, 0 ≤ w₀ i j := fun i j => mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg _)
  have hdiff_surv := survFormC_diff_le_cauchy_schwarz R p hp h₀ h₁ f
  have htr_gap := traceFormC_sub_survFormC_le_gridCubeMean R hw₀ delMean f
  have hsurv_le_Eb : survFormC R w₀ f ≤ C_b * E_b := (survFormC_le_traceFormC R hw₀ f).trans hbroad_hi
  have hsqrt_prod :
      Real.sqrt (survFormC R (fun i j => p i * p j * ‖h₁ i j - h₀ i j‖ ^ 2) f) * Real.sqrt (survFormC R w₀ f) ≤
        Real.sqrt (ε₃ * C_b) * E_b := by
    calc _ ≤ Real.sqrt (ε₃ * E_b) * Real.sqrt (C_b * E_b) :=
          mul_le_mul (Real.sqrt_le_sqrt heq3) (Real.sqrt_le_sqrt hsurv_le_Eb) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((ε₃ * C_b) * E_b ^ 2) := by rw [← Real.sqrt_mul (mul_nonneg hε₃ hEb)]; congr 1; ring
      _ = Real.sqrt (ε₃ * C_b) * E_b := by rw [Real.sqrt_mul (mul_nonneg hε₃ hCb), Real.sqrt_sq hEb]
  have hmain : |survFormC R w₁ f - traceFormC R w₀ f| ≤ (2 * Real.sqrt (ε₃ * C_b) + ε₃ + ε₄) * E_b := by
    rw [show survFormC R w₁ f - traceFormC R w₀ f = (survFormC R w₁ f - survFormC R w₀ f) - (traceFormC R w₀ f - survFormC R w₀ f) by ring]
    have htri := abs_sub (survFormC R w₁ f - survFormC R w₀ f) (traceFormC R w₀ f - survFormC R w₀ f)
    rw [abs_of_nonneg htr_gap.1] at htri
    linarith [htr_gap.2.trans heq4]
  refine ⟨hmain, hmain.trans (by
    calc (2 * Real.sqrt (ε₃ * C_b) + ε₃ + ε₄) * E_b
        ≤ (2 * Real.sqrt (ε₃ * C_b) + ε₃ + ε₄) * (C_tr * traceFormC R w₀ f) :=
          mul_le_mul_of_nonneg_left hbroad_lo (by linarith [Real.sqrt_nonneg (ε₃ * C_b)])
      _ = ((2 * Real.sqrt (ε₃ * C_b) + ε₃ + ε₄) * C_tr) * traceFormC R w₀ f := by ring)⟩

/-! ### 6C. 2-Homogeneity, Dual Form, Zero-Padding Trace Duality & Primal-to-Dual Comparison -/

omit [DecidableEq Ω] in
lemma dirichletFormC_smul_real (w : Ω → Ω → ℝ) (c : ℝ) (g : Ω → ℂ) :
    dirichletFormC w ((c : ℂ) • g) = c ^ 2 * dirichletFormC w g := by
  unfold dirichletFormC
  have hpt : ∀ i j : Ω,
      w i j * ‖((c : ℂ) • g) i - ((c : ℂ) • g) j‖ ^ 2 = c ^ 2 * (w i j * ‖g i - g j‖ ^ 2) := by
    intro i j
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [hpt, ← Finset.mul_sum]
  ring

omit [Fintype Ω] [DecidableEq Ω] in
lemma survFormC_smul_real (R : Finset Ω) (w : Ω → Ω → ℝ) (c : ℝ) (f : Ω → ℂ) :
    survFormC R w ((c : ℂ) • f) = c ^ 2 * survFormC R w f := by
  unfold survFormC
  have hpt : ∀ i j : Ω,
      w i j * ‖((c : ℂ) • f) i - ((c : ℂ) • f) j‖ ^ 2 = c ^ 2 * (w i j * ‖f i - f j‖ ^ 2) := by
    intro i j
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [hpt, ← Finset.mul_sum]
  ring

lemma traceFormC_smul_real (R : Finset Ω) {w : Ω → Ω → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (c : ℝ) (f : Ω → ℂ) :
    traceFormC R w ((c : ℂ) • f) = c ^ 2 * traceFormC R w f := by
  by_cases hc : c = 0
  · subst hc
    simp only [Complex.ofReal_zero, zero_smul, zero_pow two_ne_zero, zero_mul]
    apply le_antisymm
    · have hle := traceFormC_le_of_extension R hw (0 : Ω → ℂ) (0 : Ω → ℂ) (fun _ _ => rfl)
      have h0 : dirichletFormC w (0 : Ω → ℂ) = 0 := by simp [dirichletFormC]
      linarith
    · exact (survFormC_nonneg R hw 0).trans (survFormC_le_traceFormC R hw 0)
  · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    apply le_antisymm
    · rw [← div_le_iff₀' hc2]
      unfold traceFormC
      refine le_csInf ⟨dirichletFormC w f, f, fun _ _ => rfl, rfl⟩ ?_
      rintro y ⟨g, hgf, rfl⟩
      rw [div_le_iff₀' hc2, ← dirichletFormC_smul_real w c g]
      exact traceFormC_le_of_extension R hw ((c : ℂ) • f) ((c : ℂ) • g) fun i hi => by
        simp [hgf i hi]
    · unfold traceFormC
      refine le_csInf ⟨dirichletFormC w ((c : ℂ) • f), (c : ℂ) • f, fun _ _ => rfl, rfl⟩ ?_
      rintro y ⟨g, hgf, rfl⟩
      let h : Ω → ℂ := ((c⁻¹ : ℝ) : ℂ) • g
      have hhf : ∀ i ∈ R, h i = f i := fun i hi => by
        simp only [h, Pi.smul_apply, smul_eq_mul, hgf i hi]
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc, Complex.ofReal_one, one_mul]
      have hgh : g = (c : ℂ) • h := by
        funext i
        simp only [h, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc, Complex.ofReal_one, one_mul]
      rw [hgh, dirichletFormC_smul_real w c h]
      exact mul_le_mul_of_nonneg_left (traceFormC_le_of_extension R hw f h hhf) hc2.le

/-- Dual energy `D*(z) = sup_f (2 Re⟨z, f⟩ - D(f))`. -/
def dualForm (D : (Ω → ℂ) → ℝ) (z : Ω → ℂ) : ℝ :=
  sSup { y : ℝ | ∃ f : Ω → ℂ, y = 2 * (Traces.cInner z f).re - D f }

/-- Zero-padded charge `zeroPad R z` equal to `z` on `R` and `0` outside `R`. -/
def zeroPad (R : Finset Ω) (z : Ω → ℂ) : Ω → ℂ :=
  fun i => if i ∈ R then z i else 0

/-- **Exact Zero-Padding Trace Duality**:
`X_tr(z) = X_0(pad_0(z))` unconditionally for every charge `z` with finite dual energy. -/
theorem dualForm_traceFormC_eq_zeroPad (R : Finset Ω) {w : Ω → Ω → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (z : Ω → ℂ)
    (hbdd : BddAbove { y : ℝ | ∃ g : Ω → ℂ, y = 2 * (Traces.cInner (zeroPad R z) g).re - dirichletFormC w g }) :
    dualForm (traceFormC R w) (zeroPad R z) = dualForm (dirichletFormC w) (zeroPad R z) := by
  have hinner_eq : ∀ f g : Ω → ℂ, (∀ i ∈ R, g i = f i) →
      Traces.cInner (zeroPad R z) g = Traces.cInner (zeroPad R z) f := fun f g hgf =>
    Finset.sum_congr rfl fun i _ => by unfold zeroPad; by_cases hi : i ∈ R <;> simp [hi, hgf]
  have hle_of_ub : ∀ (M : ℝ), (∀ g : Ω → ℂ, 2 * (Traces.cInner (zeroPad R z) g).re - dirichletFormC w g ≤ M) →
      ∀ f : Ω → ℂ, 2 * (Traces.cInner (zeroPad R z) f).re - traceFormC R w f ≤ M := fun M hM f => by
    have hle : 2 * (Traces.cInner (zeroPad R z) f).re - M ≤ traceFormC R w f :=
      le_csInf ⟨dirichletFormC w f, f, fun _ _ => rfl, rfl⟩ fun _ ⟨g, hgf, hd⟩ => by
        have hMg := hM g; rw [hinner_eq f g hgf] at hMg; linarith
    linarith
  have hbdd_tr : BddAbove { y : ℝ | ∃ f : Ω → ℂ, y = 2 * (Traces.cInner (zeroPad R z) f).re - traceFormC R w f } := by
    rcases hbdd with ⟨M, hM⟩; exact ⟨M, fun _ ⟨f, hy⟩ => hy ▸ hle_of_ub M (fun g => hM ⟨g, rfl⟩) f⟩
  apply le_antisymm
  · exact csSup_le ⟨2 * (Traces.cInner (zeroPad R z) 0).re - traceFormC R w 0, 0, rfl⟩ fun _ ⟨f, hy⟩ =>
      hy ▸ hle_of_ub _ (fun g => le_csSup hbdd ⟨g, rfl⟩) f
  · exact csSup_le ⟨2 * (Traces.cInner (zeroPad R z) 0).re - dirichletFormC w 0, 0, rfl⟩ fun _ ⟨g, hy⟩ => by
      have htr := traceFormC_le_of_extension R hw g g (fun _ _ => rfl)
      have hsup : 2 * (Traces.cInner (zeroPad R z) g).re - traceFormC R w g ≤
          dualForm (traceFormC R w) (zeroPad R z) := le_csSup hbdd_tr ⟨g, rfl⟩
      linarith

omit [DecidableEq Ω] in
lemma dualForm_scale (D : (Ω → ℂ) → ℝ) (z : Ω → ℂ) {c : ℝ} (hc : 0 < c)
    (h2hom : ∀ (a : ℝ) (f : Ω → ℂ), D ((a : ℂ) • f) = a ^ 2 * D f)
    (hbdd : BddAbove { y : ℝ | ∃ f : Ω → ℂ, y = 2 * (Traces.cInner z f).re - D f }) :
    dualForm (fun f => c * D f) z = c⁻¹ * dualForm D z := by
  have hre_smul : ∀ (a : ℝ) (f : Ω → ℂ), (Traces.cInner z ((a : ℂ) • f)).re = a * (Traces.cInner z f).re := fun a f => by
    rw [Traces.cInner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hscale_ub : ∀ M : ℝ, (∀ g : Ω → ℂ, 2 * (Traces.cInner z g).re - D g ≤ M) →
      ∀ f : Ω → ℂ, 2 * (Traces.cInner z f).re - c * D f ≤ c⁻¹ * M := fun M hM f => by
    have hMf := hM ((c : ℂ) • f); rw [hre_smul c f, h2hom c f] at hMf
    have hdiv := mul_le_mul_of_nonneg_left hMf (inv_nonneg.mpr hc.le)
    rw [show c⁻¹ * (2 * (c * (Traces.cInner z f).re) - c ^ 2 * D f) = 2 * (Traces.cInner z f).re - c * D f by field_simp [hc.ne']] at hdiv
    exact hdiv
  have hbdd_c : BddAbove { y : ℝ | ∃ f : Ω → ℂ, y = 2 * (Traces.cInner z f).re - c * D f } := by
    rcases hbdd with ⟨M, hM⟩; exact ⟨c⁻¹ * M, fun _ ⟨f, hy⟩ => hy ▸ hscale_ub M (fun g => hM ⟨g, rfl⟩) f⟩
  apply le_antisymm
  · exact csSup_le ⟨2 * (Traces.cInner z 0).re - c * D 0, 0, rfl⟩ fun _ ⟨f, hy⟩ =>
      hy ▸ hscale_ub _ (fun g => le_csSup hbdd ⟨g, rfl⟩) f
  · rw [← le_div_iff₀' (inv_pos.mpr hc)]
    refine csSup_le ⟨2 * (Traces.cInner z 0).re - D 0, 0, rfl⟩ fun _ ⟨g, hy⟩ => ?_
    have hsup : 2 * (Traces.cInner z (((c⁻¹ : ℝ) : ℂ) • g)).re - c * D (((c⁻¹ : ℝ) : ℂ) • g) ≤
        dualForm (fun f => c * D f) z := le_csSup hbdd_c ⟨((c⁻¹ : ℝ) : ℂ) • g, rfl⟩
    rw [hre_smul c⁻¹ g, h2hom c⁻¹ g, show 2 * (c⁻¹ * (Traces.cInner z g).re) - c * (c⁻¹ ^ 2 * D g) =
      c⁻¹ * (2 * (Traces.cInner z g).re - D g) by field_simp [hc.ne']] at hsup
    have hmul := mul_le_mul_of_nonneg_left hsup hc.le
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
    rw [hy, div_inv_eq_mul]; linarith

omit [DecidableEq Ω] in
/-- **Primal-to-Dual Form Comparison**:
`(1 - ε) D_tr ≤ D₁ ≤ (1 + ε) D_tr` (`0 ≤ ε < 1`) implies `(1 + ε)⁻¹ D_tr*(z) ≤ D₁*(z) ≤ (1 - ε)⁻¹ D_tr*(z)`. -/
theorem dualForm_comparison_of_primal (D₁ D_tr : (Ω → ℂ) → ℝ) (z : Ω → ℂ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (h2hom : ∀ (a : ℝ) (f : Ω → ℂ), D_tr ((a : ℂ) • f) = a ^ 2 * D_tr f)
    (hlo : ∀ f, (1 - ε) * D_tr f ≤ D₁ f) (hhi : ∀ f, D₁ f ≤ (1 + ε) * D_tr f)
    (hbdd : BddAbove { y : ℝ | ∃ f : Ω → ℂ, y = 2 * (Traces.cInner z f).re - D_tr f }) :
    (1 + ε)⁻¹ * dualForm D_tr z ≤ dualForm D₁ z ∧ dualForm D₁ z ≤ (1 - ε)⁻¹ * dualForm D_tr z := by
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have h1p : 0 < 1 + ε := by linarith
  have hbdd_m : BddAbove { y : ℝ | ∃ f : Ω → ℂ, y = 2 * (Traces.cInner z f).re - (1 - ε) * D_tr f } := by
    rcases hbdd with ⟨M, hM⟩
    refine ⟨(1 - ε)⁻¹ * M, fun _ ⟨f, hy⟩ => ?_⟩
    have hMf := hM ⟨((1 - ε : ℝ) : ℂ) • f, rfl⟩
    rw [Traces.cInner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h2hom (1 - ε) f] at hMf
    have hdiv := mul_le_mul_of_nonneg_left hMf (inv_nonneg.mpr h1m.le)
    rw [show (1 - ε)⁻¹ * (2 * ((1 - ε) * (Traces.cInner z f).re) - (1 - ε) ^ 2 * D_tr f) =
      2 * (Traces.cInner z f).re - (1 - ε) * D_tr f by field_simp [h1m.ne']] at hdiv
    linarith
  have hbdd₁ : BddAbove { y : ℝ | ∃ f : Ω → ℂ, y = 2 * (Traces.cInner z f).re - D₁ f } := by
    rcases hbdd_m with ⟨M, hM⟩; exact ⟨M, fun _ ⟨f, hy⟩ => by linarith [hM ⟨f, rfl⟩, hlo f]⟩
  refine ⟨?_, ?_⟩
  · rw [← dualForm_scale D_tr z h1p h2hom hbdd]
    exact csSup_le ⟨2 * (Traces.cInner z 0).re - (1 + ε) * D_tr 0, 0, rfl⟩ fun _ ⟨f, hy⟩ => by
      dsimp only at hy
      have h1 : 2 * (Traces.cInner z f).re - D₁ f ≤ dualForm D₁ z := le_csSup hbdd₁ ⟨f, rfl⟩
      linarith [hhi f]
  · rw [← dualForm_scale D_tr z h1m h2hom hbdd]
    exact csSup_le ⟨2 * (Traces.cInner z 0).re - D₁ 0, 0, rfl⟩ fun _ ⟨f, hy⟩ => by
      have h1 : 2 * (Traces.cInner z f).re - (1 - ε) * D_tr f ≤
          dualForm (fun f => (1 - ε) * D_tr f) z := le_csSup hbdd_m ⟨f, rfl⟩
      linarith [hlo f]

end SimultaneousFormComparison

end PoincareAndFormComparison

/-!
================================================================================
## Section 7: Second Reset Compatibility & One-Stage Deterministic Closure

================================================================================
-/

section SecondResetAndStageClosure

/-- Elementary logarithmic absorption: for any `θ > 0` and `t > 0`,
`log (2 / t) ≤ (2 ^ θ / θ) · t ^ (-θ)`. -/
lemma log_two_div_le_rpow {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) :
    Real.log (2 / t) ≤ (2 ^ θ / θ) * t ^ (-θ) := by
  have hpos : 0 < 2 / t := div_pos (by norm_num) ht
  have hpow : 0 < (2 / t) ^ θ := Real.rpow_pos_of_pos hpos θ
  have hlog_le : Real.log ((2 / t) ^ θ) ≤ (2 / t) ^ θ := by
    have h := Real.add_one_le_exp (Real.log ((2 / t) ^ θ))
    rw [Real.exp_log hpow] at h
    linarith
  rw [Real.log_rpow hpos] at hlog_le
  have hdiv := (le_div_iff₀' hθ).mpr hlog_le
  have hrhs : (2 / t) ^ θ / θ = (2 ^ θ / θ) * t ^ (-θ) := by
    rw [Real.div_rpow (by norm_num) ht.le, Real.rpow_neg ht.le]
    ring
  linarith

/-- **Second Reset Slack Absorption**:
Because `s/2 > k`, the `O(t^{s/2} log(2/t))` perturbation of the second reset fits inside
the remaining half-slack `((q^k - q)/2) t^k` preserved from `sweep_sharp_diag_half_slack`! -/
theorem second_reset_slack_absorption {q C₂ t : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hC₂ : 0 < C₂) (ht0 : 0 < t)
    (ht_small :
      let θ := (Freedman.sPar / 2 - Freedman.kPar) / 2
      t ≤ (((q ^ Freedman.kPar - q) / 2) / (C₂ * (2 ^ θ / θ))) ^ (θ⁻¹)) :
    C₂ * t ^ (Freedman.sPar / 2) * Real.log (2 / t) ≤
      ((q ^ Freedman.kPar - q) / 2) * t ^ Freedman.kPar := by
  let θ : ℝ := (Freedman.sPar / 2 - Freedman.kPar) / 2
  have hθ : 0 < θ := by
    dsimp only [θ]; simp only [Freedman.kPar, Freedman.aStarPar, Freedman.sPar]; norm_num
  have hk1 : Freedman.kPar < 1 := by
    simp only [Freedman.kPar, Freedman.aStarPar, Freedman.sPar]; norm_num
  have hslack : 0 < (q ^ Freedman.kPar - q) / 2 := by
    linarith [Freedman.port_duality_slack_pos hq0 hq1 hk1]
  have hKpos : 0 < C₂ * (2 ^ θ / θ) := by positivity
  have hlog := log_two_div_le_rpow hθ ht0
  have hpow : t ^ θ ≤ ((q ^ Freedman.kPar - q) / 2) / (C₂ * (2 ^ θ / θ)) := by
    calc
      t ^ θ ≤ ((((q ^ Freedman.kPar - q) / 2) / (C₂ * (2 ^ θ / θ))) ^ (θ⁻¹)) ^ θ :=
        Real.rpow_le_rpow ht0.le ht_small hθ.le
      _ = ((q ^ Freedman.kPar - q) / 2) / (C₂ * (2 ^ θ / θ)) := by
        rw [← Real.rpow_mul (div_nonneg hslack.le hKpos.le), inv_mul_cancel₀ hθ.ne', Real.rpow_one]
  have hstep : C₂ * (2 ^ θ / θ) * t ^ θ ≤ (q ^ Freedman.kPar - q) / 2 :=
    (le_div_iff₀' hKpos).mp hpow
  have hexp_eq : t ^ (Freedman.sPar / 2) * t ^ (-θ) = t ^ θ * t ^ Freedman.kPar := by
    rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
    congr 1; dsimp only [θ]; ring
  calc
    C₂ * t ^ (Freedman.sPar / 2) * Real.log (2 / t)
        ≤ C₂ * t ^ (Freedman.sPar / 2) * ((2 ^ θ / θ) * t ^ (-θ)) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg hC₂.le (Real.rpow_nonneg ht0.le _))
    _ = (C₂ * (2 ^ θ / θ)) * (t ^ (Freedman.sPar / 2) * t ^ (-θ)) := by ring
    _ = (C₂ * (2 ^ θ / θ) * t ^ θ) * t ^ Freedman.kPar := by rw [hexp_eq]; ring
    _ ≤ ((q ^ Freedman.kPar - q) / 2) * t ^ Freedman.kPar :=
          mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg ht0.le _)

/-- **Master Sweep + Commit One-Stage Closure Theorem**:
Combines the sharp port-duality half-slack of the ordinary sweep (`sweep_sharp_diag_half_slack`)
with the second-reset slack absorption (`second_reset_slack_absorption`), proving full stage-to-stage
propagation `1 + q t^k + C₁ t^{a_*/2} + C₂ t^{s/2} log(2/t) ≤ 1 + (q t)^k` together with the
complete exponent certificate and multi-stage collapsed-metric slope preservation. -/
theorem sweep_and_commit_stage_closure
    {q C₁ C₂ t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (ht0 : 0 < t)
    (ht_sweep : t ≤ (((q ^ Freedman.kPar - q) / 2) / C₁) ^
      ((Freedman.aStarPar / 2 - Freedman.kPar)⁻¹))
    (ht_reset2 :
      let θ := (Freedman.sPar / 2 - Freedman.kPar) / 2
      t ≤ (((q ^ Freedman.kPar - q) / 2) / (C₂ * (2 ^ θ / θ))) ^ (θ⁻¹))
    {a M D : ℕ → ℝ} (ha0 : a 0 = 1)
    (hmetric_step : ∀ j, a j - 6 * M j / D j ≤ a (j + 1))
    {n : ℕ} (hmetric_sum : ∑ j ∈ Finset.range n, 6 * M j / D j ≤ 1 / 2) :
    1 + q * t ^ Freedman.kPar + C₁ * t ^ (Freedman.aStarPar / 2) +
        C₂ * t ^ (Freedman.sPar / 2) * Real.log (2 / t) ≤
      1 + (q * t) ^ Freedman.kPar ∧
    (1 / 2 : ℝ) ≤ a n ∧
    (0 < (8 : ℝ) - 1 - Freedman.ehPar ∧ 0 < (24 : ℝ) - 1 - Freedman.ehPar) := by
  have h1 := sweep_sharp_diag_half_slack hq0 hq1 hC₁ ht0 ht_sweep
  have h2 := second_reset_slack_absorption hq0 hq1 hC₂ ht0 ht_reset2
  have hm := Replay.metric_multistage_slope_ge_half ha0 hmetric_step n hmetric_sum
  have hcert := Freedman.exponent_certificate_complete
  exact ⟨by linarith, hm, hcert.2.2.2.2.2.2.2.2.2.1, hcert.2.2.2.2.2.2.2.2.2.2.1⟩

end SecondResetAndStageClosure

end

end Anderson3D.SweepCommit
