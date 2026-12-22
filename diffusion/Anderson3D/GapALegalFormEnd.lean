import Anderson3D.GapALegalFormPhase

/-!
# Part A, O2: the Möbius endpoint of a two-port sweep

`mobius_schurRel`: eliminating all lost sites and all bit ports from the duplicated kernel gives
`q T (1 - w T)⁻¹`, where `T` is the kernel after elimination of the lost sites.
`sweep_mobius_decomposition`: the same with the accumulated records, for a sweep whose tiles satisfy
`PhaseSeq.TileRecords`.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.SweepReset
open AndersonTools
open scoped Matrix

noncomputable section

variable {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

/-- Sites of `X` reached by `φ`. -/
def siteImg (φ : B → X) : Finset X := Finset.univ.image φ

/-- Reserve ports of the surviving sites. -/
def resImg (φ : B → X) : Finset (X ⊕ X) := Finset.univ.image fun b => Sum.inr (φ b)

/-- Zero padding along an injection. -/
def padBy (φ : B → X) (g : B → ℂ) : X → ℂ := fun x => ∑ b, if φ b = x then g b else 0

omit [Fintype X] [DecidableEq B] in
lemma padBy_apply {φ : B → X} (hφ : Function.Injective φ) (g : B → ℂ) (b : B) :
    padBy φ g (φ b) = g b := by
  classical
  unfold padBy; rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc; simp [hφ.ne hc]
  · simp

omit [Fintype X] [DecidableEq B] in
lemma padBy_off {φ : B → X} (g : B → ℂ) {x : X} (hx : x ∉ siteImg φ) : padBy φ g x = 0 :=
  Finset.sum_eq_zero fun b _ => by
    rw [ite_eq_right]; rintro rfl; exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ _))

omit [DecidableEq B] in
lemma sum_supp {φ : B → X} (hφ : Function.Injective φ) {f : X → ℂ} (hf : ∀ x ∉ siteImg φ, f x = 0) :
    ∑ x, f x = ∑ b, f (φ b) := by
  rw [← Finset.sum_subset (Finset.subset_univ (siteImg φ)) fun x _ hx => hf x hx]
  unfold siteImg; exact Finset.sum_image fun a _ b _ h => hφ h

omit [DecidableEq B] in
/-- Compression of an operator bound to a set of coordinates. -/
lemma opNormLe_submatrix {φ : B → X} (hφ : Function.Injective φ) {M : Matrix X X ℂ} {C : ℝ}
    (hM : Traces.OpNormLe M C) : Traces.OpNormLe (M.submatrix φ φ) C := by
  refine (Traces.opNormLe_iff_sq _ hM.1).mpr fun g => ?_
  have h := (Traces.opNormLe_iff_sq _ hM.1).mp hM (padBy φ g)
  have h1 : Traces.vecNormSq (padBy φ g) = Traces.vecNormSq g := by
    unfold Traces.vecNormSq
    have := sum_supp (φ := φ) hφ (f := fun x => ((‖padBy φ g x‖ ^ 2 : ℝ) : ℂ))
      fun x hx => by simp [padBy_off g hx]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum] at this
    rw [Complex.ofReal_inj.mp this]
    exact Finset.sum_congr rfl fun b _ => by rw [padBy_apply hφ]
  have h2 : ∀ b, (M.submatrix φ φ *ᵥ g) b = (M *ᵥ padBy φ g) (φ b) := fun b => by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [sum_supp hφ fun x hx => by rw [padBy_off g hx, mul_zero]]
    exact Finset.sum_congr rfl fun c _ => by rw [padBy_apply hφ]
  have h3 : Traces.vecNormSq (M.submatrix φ φ *ᵥ g) ≤ Traces.vecNormSq (M *ᵥ padBy φ g) := by
    unfold Traces.vecNormSq
    calc ∑ b, ‖(M.submatrix φ φ *ᵥ g) b‖ ^ 2 = ∑ x ∈ siteImg φ, ‖(M *ᵥ padBy φ g) x‖ ^ 2 := by
          unfold siteImg; rw [Finset.sum_image fun a _ b _ h => hφ h]
          exact Finset.sum_congr rfl fun b _ => by rw [h2]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rw [← h1]; exact h3.trans h

/-- Kernel on ports supported on the surviving reserve ports, from a kernel on `B`. -/
def liftRes (φ : B → X) (N : Matrix B B ℂ) : Matrix (X ⊕ X) (X ⊕ X) ℂ := fun p p' =>
  ∑ b, ∑ b', if Sum.inr (φ b) = p ∧ Sum.inr (φ b') = p' then N b b' else 0

omit [Fintype X] [DecidableEq B] in
lemma liftRes_supp (φ : B → X) (N : Matrix B B ℂ) : SuppOn (resImg φ) (liftRes φ N) := by
  classical
  intro p p' h
  by_contra hc
  refine h (Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b' _ => ite_eq_right ?_)
  rintro ⟨rfl, rfl⟩
  exact hc ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

omit [Fintype X] [DecidableEq B] in
lemma liftRes_apply {φ : B → X} (hφ : Function.Injective φ) (N : Matrix B B ℂ) (b b' : B) :
    liftRes φ N (.inr (φ b)) (.inr (φ b')) = N b b' := by
  classical
  unfold liftRes
  rw [Finset.sum_eq_single b, Finset.sum_eq_single b']
  · simp
  · intro c _ hc; simp [hφ.ne hc]
  · simp
  · intro c _ hc; exact Finset.sum_eq_zero fun c' _ => by simp [hφ.ne hc]
  · simp

omit [DecidableEq X] in
/-- The duplicated kernel factors through the isometry `v ↦ (√w v, √q v)`. -/
lemma dup_mulVec {w q : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q) (K : Matrix X X ℂ) (u : X ⊕ X → ℂ) :
    let v : X → ℂ := fun i => ((Real.sqrt w : ℝ) : ℂ) * u (.inl i) + ((Real.sqrt q : ℝ) : ℂ) * u (.inr i)
    (∀ i, (Replay.dupMat w q K *ᵥ u) (.inl i) = ((Real.sqrt w : ℝ) : ℂ) * (K *ᵥ v) i) ∧
      ∀ i, (Replay.dupMat w q K *ᵥ u) (.inr i) = ((Real.sqrt q : ℝ) : ℂ) * (K *ᵥ v) i := by
  intro v
  have h1 : ((Real.sqrt w : ℝ) : ℂ) * ((Real.sqrt w : ℝ) : ℂ) = (w : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hw
  have h2 : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hq
  have h3 : ((Real.sqrt (w * q) : ℝ) : ℂ) = ((Real.sqrt w : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) := by
    rw [Real.sqrt_mul hw]; push_cast; ring
  constructor <;> intro i <;>
    simp only [Replay.dupMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul] <;>
    rw [← Finset.sum_add_distrib, Finset.mul_sum] <;>
    refine Finset.sum_congr rfl fun j _ => ?_ <;> simp only [v, h3]
  · linear_combination -(K i j * u (.inl j)) * h1
  · linear_combination -(K i j * u (.inr j)) * h2

/-- **Endpoint Schur complement of the duplicated kernel**. -/
theorem mobius_schurRel {φ : B → X} (hφ : Function.Injective φ) {w q : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q)
    (hwq : w + q = 1) {R T : Matrix X X ℂ} (hT : SchurRel (siteImg φ) R T)
    {Pm : Matrix B B ℂ} (hPm : (1 - (w : ℂ) • T.submatrix φ φ) * Pm = 1) :
    SchurRel (resImg φ) (Replay.dupMat w q R) (liftRes φ ((q : ℂ) • T.submatrix φ φ * Pm)) := by
  intro v hv
  set T' := T.submatrix φ φ
  let g : B → ℂ := fun b => v (.inr (φ b))
  let x : B → ℂ := Pm *ᵥ g
  have hx : ∀ b, x b - (w : ℂ) * (T' *ᵥ x) b = g b := fun b => by
    have h : (1 - (w : ℂ) • T') *ᵥ x = g := by rw [Matrix.mulVec_mulVec, hPm, Matrix.one_mulVec]
    have := congrFun h b
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at this
  obtain ⟨e, he1, he2, he3⟩ := hT (padBy φ x) fun i hi => padBy_off x hi
  have hTx : ∀ b, (T *ᵥ padBy φ x) (φ b) = (T' *ᵥ x) b := fun b => by
    simp only [T', Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [sum_supp hφ fun y hy => by rw [padBy_off x hy, mul_zero]]
    exact Finset.sum_congr rfl fun c _ => by rw [padBy_apply hφ]
  have hmem : ∀ b, φ b ∈ siteImg φ := fun b => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hsw : ((Real.sqrt w : ℝ) : ℂ) * ((Real.sqrt w : ℝ) : ℂ) = (w : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hw
  have hsq : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hq
  have hwqc : (w : ℂ) + (q : ℂ) = 1 := by exact_mod_cast hwq
  -- the solution on the two ports; `√q e` is its component in the range of the isometry
  let u : X ⊕ X → ℂ := fun p => match p with
    | .inl i => ((Real.sqrt w : ℝ) : ℂ) * (((Real.sqrt q : ℝ) : ℂ) * (R *ᵥ e) i)
    | .inr i => if i ∈ siteImg φ then v (.inr i)
        else ((Real.sqrt q : ℝ) : ℂ) * (((Real.sqrt q : ℝ) : ℂ) * (R *ᵥ e) i)
  have hcomb : (fun i => ((Real.sqrt w : ℝ) : ℂ) * u (.inl i) + ((Real.sqrt q : ℝ) : ℂ) * u (.inr i)) =
      ((Real.sqrt q : ℝ) : ℂ) • e := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ siteImg φ
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hi
      simp only [u, hi, ↓reduceIte]
      rw [he2 _ hi, hTx, he1 _ hi, padBy_apply hφ, show v (.inr (φ b)) = g b from rfl, ← hx b]
      linear_combination ((Real.sqrt q : ℝ) : ℂ) * (T' *ᵥ x) b * hsw
    · simp only [u, hi, ↓reduceIte]
      rw [he3 i hi]
      linear_combination ((Real.sqrt q : ℝ) : ℂ) * e i * hsw + ((Real.sqrt q : ℝ) : ℂ) * e i * hsq +
        ((Real.sqrt q : ℝ) : ℂ) * e i * hwqc
  have hdec := dup_mulVec hw hq R u
  dsimp only at hdec; rw [hcomb] at hdec
  have hRe : ∀ i, (R *ᵥ (((Real.sqrt q : ℝ) : ℂ) • e)) i = ((Real.sqrt q : ℝ) : ℂ) * (R *ᵥ e) i :=
    fun i => by rw [Matrix.mulVec_smul]; rfl
  refine ⟨u, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hp
    simp only [u, hmem b, ↓reduceIte]
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hp
    rw [hdec.2, hRe, he2 _ (hmem b), hTx]
    have h1 : (liftRes φ ((q : ℂ) • T' * Pm) *ᵥ v) (.inr (φ b)) = (((q : ℂ) • T' * Pm) *ᵥ g) b := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero, zero_add,
        sum_supp hφ (f := fun y => liftRes φ ((q : ℂ) • T' * Pm) (.inr (φ b)) (.inr y) * v (.inr y))]
      · exact Finset.sum_congr rfl fun c _ => by rw [liftRes_apply hφ]
      · intro y hy
        have : (Sum.inr y : X ⊕ X) ∉ resImg φ := fun h => hy (by
          obtain ⟨c, -, hc⟩ := Finset.mem_image.mp h
          rw [← Sum.inr.inj hc]; exact hmem c)
        rw [hv _ this, mul_zero]
      · intro y _
        have : (Sum.inl y : X ⊕ X) ∉ resImg φ := fun h => by
          obtain ⟨c, -, hc⟩ := Finset.mem_image.mp h; cases hc
        rw [hv _ this, mul_zero]
    rw [h1, Matrix.smul_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul]
    linear_combination (T' *ᵥ x) b * hsq
  · rcases p with i | i
    · rw [hdec.1, hRe]
    · have hi : i ∉ siteImg φ := fun h => hp (by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image_of_mem _ (Finset.mem_univ b))
      rw [hdec.2, hRe]; simp only [u, hi, ↓reduceIte]

omit [DecidableEq X] in
/-- Cost of a diagonal congruence close to one on the shifted ball. -/
lemma ball_congr_diag [DecidableEq X] {K : Matrix X X ℂ} {D : X → ℂ} {ρ δ : ℝ} (hδ : 0 ≤ δ)
    (hB : Ball K ρ) (hD : ∀ i, ‖D i - 1‖ ≤ δ) :
    Ball (Matrix.diagonal D * K * Matrix.diagonal D) (ρ + δ * (2 + δ) * (2 * ρ + 1) / 2) := by
  have h1 : Traces.OpNormLe (1 : Matrix X X ℂ) 1 := ⟨zero_le_one, fun v => by simp⟩
  have hK : Traces.OpNormLe K (2 * ρ + 1) := by
    have h := Traces.opNormLe_add (Traces.opNormLe_smul (2 : ℂ) hB) (Traces.opNormLe_smul (-1 : ℂ) h1)
    have e : (2 : ℂ) • (((1 : ℂ) / 2) • (1 + K)) + (-1 : ℂ) • (1 : Matrix X X ℂ) = K := by
      rw [smul_smul]; norm_num
    rw [e] at h; simpa using h
  set F : X → ℂ := fun i => D i - 1
  have hF := Traces.opNormLe_diagonal F hδ hD
  have hDF : Matrix.diagonal D = 1 + Matrix.diagonal F := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_add]; congr 1; funext i; simp [F]
  have hsplit : ((1 : ℂ) / 2) • (1 + Matrix.diagonal D * K * Matrix.diagonal D) =
      ((1 : ℂ) / 2) • (1 + K) + ((1 : ℂ) / 2) • (Matrix.diagonal F * K + K * Matrix.diagonal F +
        Matrix.diagonal F * K * Matrix.diagonal F) := by
    rw [hDF, ← smul_add]; congr 1; noncomm_ring
  unfold Ball
  rw [hsplit]
  have hE := Traces.opNormLe_smul ((1 : ℂ) / 2) (Traces.opNormLe_add (Traces.opNormLe_add
    (Traces.opNormLe_mul hF hK) (Traces.opNormLe_mul hK hF))
    (Traces.opNormLe_mul (Traces.opNormLe_mul hF hK) hF))
  refine Traces.opNormLe_mono (Traces.opNormLe_add hB hE) (le_of_eq ?_)
  norm_num; ring

/-- **O2: endpoint Möbius decomposition of a sweep**.
Inputs: the port sequence `Q` starts at the duplicated entering kernel `K_in` and ends on the reserve
ports of the surviving sites `φ : B → X`; conversions act equally on both ports of a site and their
total factor is within `δD` of one; deletion pivots are invertible; the tile records satisfy
`TileRecords`. Conclusion: with `T` the kernel after ELIMINATION of the lost sites from the
gauge-transformed entering kernel, the surviving kernel is `q T (1 - w T)⁻¹ + E`. -/
theorem sweep_mobius_decomposition {φ : B → X} (hφ : Function.Injective φ) {w q ρ δD ε_J Bc ρ₁ : ℝ}
    (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hwq : w + q = 1) (Q : PhaseSeq (X ⊕ X)) (hL : Q.Laws)
    {K_in : Matrix X X ℂ} (hsym : K_inᵀ = K_in) (hρ : 1 / 2 < ρ) (hB : Ball K_in ρ)
    (h0 : Q.K 0 = Replay.dupMat w q K_in) (hSn : Q.S Q.n = resImg φ)
    (hKn : SuppOn (resImg φ) (Q.K Q.n))
    (hpiv : ∀ k < Q.n, IsUnit (1 - pivotBlock (Q.S k \ Q.S (k + 1)) (Q.K k)).det)
    (hports : ∀ i, Q.cumFrom 0 Q.n (.inl i) = Q.cumFrom 0 Q.n (.inr i)) (hδD : 0 ≤ δD)
    (hD : ∀ i, ‖Q.cumFrom 0 Q.n (.inr i) - 1‖ ≤ δD)
    {N : ℕ} {bd : ℕ → ℕ} {Qa : ℕ → Finset (X ⊕ X)} {F : ℕ → (X ⊕ X) → (X ⊕ X) → ℝ} {δ : ℝ} {M_ov : ℕ}
    (hrec : Q.TileRecords N bd Qa ε_J F δ) (hεJ : 0 ≤ ε_J) (hBc : 0 ≤ Bc)
    (hc : ∀ k ≤ Q.n, ∀ i, ‖Q.cumFrom k (Q.n - k) i‖ ≤ Bc)
    (hov : ∀ p, ((Finset.range N).filter fun a => p ∈ Qa a).card ≤ M_ov)
    (hρ₁ : ρ + δD * (2 + δD) * (2 * ρ + 1) / 2 +
      Bc ^ 2 * (M_ov * ε_J + δ) / 2 ≤ ρ₁) (hρ₁1 : ρ₁ < 1) :
    ∃ T E : Matrix B B ℂ,
      Ball T (ρ + δD * (2 + δD) * (2 * ρ + 1) / 2) ∧
      Traces.OpNormLe E ((1 - ρ₁)⁻¹ ^ 2 * (Bc ^ 2 * (M_ov * ε_J + δ))) ∧
      ∀ Pm : Matrix B B ℂ, (1 - (w : ℂ) • T) * Pm = 1 →
        (Q.K Q.n).submatrix (fun b => Sum.inr (φ b)) (fun b => Sum.inr (φ b)) =
          (q : ℂ) • T * Pm + E := by
  have hq : 0 ≤ q := by linarith
  set D : X → ℂ := fun i => Q.cumFrom 0 Q.n (.inr i) with hDdef
  set ρ' := ρ + δD * (2 + δD) * (2 * ρ + 1) / 2 with hρ'
  set ε := Bc ^ 2 * (M_ov * ε_J + δ) with hε
  have hErr : Traces.OpNormLe (Q.errFrom 0 Q.n) ε := Q.errFrom_norm_le hrec hεJ hBc hc hov
  have hρρ' : ρ ≤ ρ' := by rw [hρ']; have : 0 ≤ δD * (2 + δD) * (2 * ρ + 1) / 2 := by positivity
                           linarith
  have hρ'1 : ρ' < 1 := by have := hErr.1; linarith
  set R : Matrix X X ℂ := Matrix.diagonal D * K_in * Matrix.diagonal D with hR
  have hBR : Ball R ρ' := ball_congr_diag hδD hB hD
  have hRsym : Rᵀ = R := by
    rw [hR, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, hsym, mul_assoc]
  have htot : Q.tot Q.n = Replay.dupMat w q R + Q.errFrom 0 Q.n := by
    have hdiag : Matrix.diagonal (Q.cumFrom 0 Q.n) =
        Matrix.fromBlocks (Matrix.diagonal D) 0 0 (Matrix.diagonal D) := by
      rw [Matrix.fromBlocks_diagonal]; congr 1; funext p
      rcases p with i | i
      · exact hports i
      · rfl
    unfold PhaseSeq.tot
    rw [h0, hdiag, Replay.dupMat_congr_diag]
  have hBdup : Ball (Replay.dupMat w q R) ρ' :=
    dupMat_shifted_cap hw.le hq hwq (by linarith) R hBR
  have hdupsym : (Replay.dupMat w q R)ᵀ = Replay.dupMat w q R := by
    unfold Replay.dupMat
    rw [Matrix.fromBlocks_transpose]; simp only [Matrix.transpose_smul, hRsym]
  have hBtot : Ball (Q.tot Q.n) ρ₁ := by
    have e : ((1 : ℂ) / 2) • (1 + Q.tot Q.n) =
        ((1 : ℂ) / 2) • (1 + Replay.dupMat w q R) + ((1 : ℂ) / 2) • Q.errFrom 0 Q.n := by
      rw [htot, ← smul_add, add_assoc]
    unfold Ball; rw [e]
    refine Traces.opNormLe_mono (Traces.opNormLe_add hBdup (Traces.opNormLe_smul ((1 : ℂ) / 2) hErr)) ?_
    norm_num; linarith
  have hBdup₁ : Ball (Replay.dupMat w q R) ρ₁ :=
    Traces.opNormLe_mono hBdup (by have := hErr.1; linarith)
  obtain ⟨T, hTs, hTrel⟩ := exists_schurRel hρ'1 hBR (siteImg φ)
  have hBT : Ball T ρ' := hTrel.ball (by linarith) hρ'1.le hBR hTs
  set T' := T.submatrix φ φ with hT'
  have hBT' : Ball T' ρ' := by
    have h := opNormLe_submatrix hφ hBT
    unfold Ball
    convert h using 1
    ext i j
    simp only [hT', Matrix.smul_apply, Matrix.add_apply, Matrix.submatrix_apply, Matrix.one_apply,
      hφ.eq_iff]
  obtain ⟨P₀, hP₀, -, -⟩ := full_sweep_shifted_mobius_contraction T' 0 hw hw2 hwq
    (by linarith) hρ'1 hBT' (ε := 0)
    ⟨le_rfl, fun v => by rw [Matrix.zero_mulVec, zero_mul]; exact le_of_eq Traces.vecNorm_zero⟩
  have hN₀ := mobius_schurRel hφ hw.le hq hwq hTrel hP₀
  have hfin := Q.schurRel_prefix hL hpiv Q.n le_rfl
  rw [hSn] at hfin
  have hlip := schur_lipschitz hρ₁1 hBdup₁ hBtot hdupsym
    (by rw [htot, add_sub_cancel_left]; exact hErr) hN₀ hfin (liftRes_supp _ _) hKn
  refine ⟨T', (Q.K Q.n - liftRes φ ((q : ℂ) • T' * P₀)).submatrix (fun b => Sum.inr (φ b))
    (fun b => Sum.inr (φ b)), hBT', opNormLe_submatrix (Sum.inr_injective.comp hφ) hlip, ?_⟩
  intro Pm hPm
  have hP : Pm = P₀ := by
    have h1 : P₀ * (1 - (w : ℂ) • T') = 1 := mul_eq_one_comm.mp hP₀
    calc Pm = P₀ * (1 - (w : ℂ) • T') * Pm := by rw [h1, one_mul]
      _ = P₀ := by rw [mul_assoc, hPm, mul_one]
  rw [hP]
  ext b b'
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply, liftRes_apply hφ]
  ring

end

end Anderson3D.GapALegalForm
