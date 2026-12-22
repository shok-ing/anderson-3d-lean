import Anderson3D.GapALegalSweep

/-!
# Part A, O3: states with one damping mass per site

Inside a sweep the surviving sites are damped with different masses: `1` before the site is
updated and `q` afterwards (`tilePhysDiag`). A `GlobalStageState` has
a single clock and cannot represent this. `MassState` keeps the mass per site. The entering state
is the case `mass = 1`, the post-sweep state (clock `q t`) the case `mass = q` (`Matches`).

* `Matches.*`: `A, U, W`, the fourth sum and the weighted defect of a stage state in terms of the
  matching `MassState`.
* `resolvent_two_sided`, `resolvent_change_le`: the exact two-sided formula
  `G' = G - G D G + G D G' D G` for a diagonal change `D` supported on `S`, and the resulting bound
  of every entry of `G' - G` by the entering columns at `S`. Pure linear algebra.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools
open scoped Matrix

noncomputable section

/-- State of the lattice in the middle of a sweep: every site has its own damping mass. -/
structure MassState (L : ℕ) [NeZero L] where
  E : ℝ
  t : ℝ
  site : Torus3D L → SiteData
  mass : Torus3D L → ℝ

namespace MassState

variable {L : ℕ} [NeZero L]

/-- Surviving (non-terminal) sites. -/
def act (M : MassState L) : Finset (Torus3D L) :=
  Finset.univ.filter fun i => (M.site i).kind ≠ .terminal

lemma mem_act {M : MassState L} {i : Torus3D L} : i ∈ M.act ↔ (M.site i).kind ≠ .terminal := by
  simp [act]

/-- Physical diagonal `a_i - m_i t r_i` (surviving) or `a_i` (terminal). -/
def diag (M : MassState L) (i : Torus3D L) : ℂ :=
  match (M.site i).kind with
  | .terminal => ((M.site i).a : ℂ)
  | _ => ((M.site i).a : ℂ) - ((M.mass i * M.t : ℝ) : ℂ) * (M.site i).rExact

/-- Physical operator. -/
def op (M : MassState L) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  -Operator.torusAdj3D L + Matrix.diagonal M.diag - (M.E : ℂ) • 1

/-- Full inverse. -/
def res (M : MassState L) : Matrix (Torus3D L) (Torus3D L) ℂ := M.op⁻¹

/-- Normalization `A_i`. -/
def A (M : MassState L) (i : Torus3D L) : ℂ :=
  if (M.site i).kind = .coupled then Replay.A_coupled (M.site i).a (M.mass i * M.t) (M.site i).rExact
  else ((M.site i).ℓ : ℂ)

/-- Lag `U_i`. -/
def U (M : MassState L) (i : Torus3D L) : ℂ :=
  if (M.site i).kind = .coupled then
    Replay.U_coupled (M.site i).a (M.mass i * M.t) (M.site i).rExact (M.res i i)
  else Replay.U_aux (M.site i).ℓ (M.site i).rExact (M.res i i)

/-- Modulus `|W_ij|` off the diagonal. -/
def W (M : MassState L) (i j : Torus3D L) : ℝ :=
  Real.sqrt ‖M.A i‖ * ‖M.res i j‖ * Real.sqrt ‖M.A j‖

/-- Physical fourth sum `H_i = ∑_{j ≠ i} (t |W_ij|²)²` at the entering clock. -/
def H4 (M : MassState L) (i : Torus3D L) : ℝ :=
  ∑ j ∈ M.act, if j = i then 0 else (M.t * M.W i j ^ 2) ^ 2

/-- Weighted defect `S_i = ∑_{j ≠ i} t |W_ij|² |U_j|²` at the entering clock. -/
def S2 (M : MassState L) (i : Torus3D L) : ℝ :=
  ∑ j ∈ M.act, if j = i then 0 else M.t * M.W i j ^ 2 * ‖M.U j‖ ^ 2

/-- The numerical data of a site (everything except the pending flag, the stored value and the
clock index, which do not enter the exact operator). -/
def CoreEq (x y : SiteData) : Prop :=
  x.kind = y.kind ∧ x.a = y.a ∧ x.ℓ = y.ℓ ∧ x.rExact = y.rExact

lemma CoreEq.refl (x : SiteData) : CoreEq x x := ⟨rfl, rfl, rfl, rfl⟩

lemma act_iff_of_core {M M' : MassState L} {i : Torus3D L} (h : CoreEq (M'.site i) (M.site i)) :
    i ∈ M'.act ↔ i ∈ M.act := by rw [mem_act, mem_act, h.1]

lemma diag_congr {M M' : MassState L} (ht : M'.t = M.t) {i : Torus3D L}
    (h : CoreEq (M'.site i) (M.site i)) (hm : M'.mass i = M.mass i) : M'.diag i = M.diag i := by
  obtain ⟨h1, h2, -, h4⟩ := h
  unfold diag; rw [h1, h2, h4, hm, ht]

lemma A_congr {M M' : MassState L} (ht : M'.t = M.t) {i : Torus3D L}
    (h : CoreEq (M'.site i) (M.site i)) (hm : M'.mass i = M.mass i) : M'.A i = M.A i := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold A; rw [h1, h2, h3, h4, hm, ht]

/-- `U_i = A_i G_ii - ρ_i`, where `ρ_i` is `r_i` (coupled) or `r_i / ℓ_i` (auxiliary). -/
def rho (M : MassState L) (i : Torus3D L) : ℂ :=
  if (M.site i).kind = .coupled then (M.site i).rExact
  else (M.site i).rExact / ((M.site i).ℓ : ℂ)

lemma U_eq (M : MassState L) (i : Torus3D L) : M.U i = M.A i * M.res i i - M.rho i := by
  unfold U A rho; split_ifs <;> rfl

lemma rho_congr {M M' : MassState L} {i : Torus3D L}
    (h : CoreEq (M'.site i) (M.site i)) : M'.rho i = M.rho i := by
  obtain ⟨h1, -, h3, h4⟩ := h
  unfold rho; rw [h1, h3, h4]

lemma W_nonneg (M : MassState L) (i j : Torus3D L) : 0 ≤ M.W i j := by unfold W; positivity

lemma H4_nonneg (M : MassState L) (i : Torus3D L) : 0 ≤ M.H4 i :=
  Finset.sum_nonneg fun j _ => by split_ifs <;> positivity

lemma op_sub (M M' : MassState L) (hE : M'.E = M.E) :
    M'.op = M.op + Matrix.diagonal (fun i => M'.diag i - M.diag i) := by
  unfold op; rw [hE, ← Matrix.diagonal_sub]; abel

lemma op_eq_negAdj_sub_diag (M : MassState L) :
    M.op = (-Operator.torusAdj3D L) - (M.E : ℂ) • 1 - Matrix.diagonal (fun i => -M.diag i) := by
  have h : Matrix.diagonal (fun i => -M.diag i) = -Matrix.diagonal M.diag :=
    (Matrix.diagonal_neg M.diag).symm
  unfold op; rw [h]; abel

lemma op_transpose (hL : 3 ≤ L) (M : MassState L) : M.opᵀ = M.op := by
  rw [op_eq_negAdj_sub_diag, Matrix.transpose_sub, Matrix.transpose_sub,
    (negTorusAdj3D_props L hL).2.1, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.diagonal_transpose]

lemma res_symm (hL : 3 ≤ L) (M : MassState L) (i j : Torus3D L) : M.res i j = M.res j i := by
  have h : M.resᵀ = M.res := by
    unfold res; rw [Matrix.transpose_nonsing_inv, op_transpose hL]
  exact (congrFun (congrFun h j) i)

/-! ### Stage states as mass states -/

/-- `M` represents the stage state `st`: same energy, same numerical site data, and on surviving
sites the damping `mass i * M.t` equals the clock of `st`. -/
structure Matches (M : MassState L) (st : GlobalStageState L) : Prop where
  hE : M.E = st.E
  core : ∀ i, CoreEq (M.site i) (st.site i)
  damp : ∀ i ∈ st.activeSet, M.mass i * M.t = st.t

/-- The entering stage state with mass one. -/
def ofStage (st : GlobalStageState L) : MassState L := ⟨st.E, st.t, st.site, fun _ => 1⟩

lemma matches_ofStage (st : GlobalStageState L) : Matches (ofStage st) st :=
  ⟨rfl, fun _ => CoreEq.refl _, fun _ _ => one_mul _⟩

variable {M : MassState L} {st : GlobalStageState L}

lemma Matches.act_eq (h : Matches M st) : M.act = st.activeSet := by
  ext i; simp only [act, GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and,
    (h.core i).1]

lemma Matches.diag_eq (h : Matches M st) (i : Torus3D L) : M.diag i = st.physDiag i := by
  obtain ⟨h1, h2, -, h4⟩ := h.core i
  unfold diag GlobalStageState.physDiag
  rw [h1, h2, h4]
  cases hk : (st.site i).kind
  · dsimp only; rw [h.damp i (by simp [GlobalStageState.activeSet, hk])]
  · dsimp only; rw [h.damp i (by simp [GlobalStageState.activeSet, hk])]
  · rfl

lemma Matches.res_eq (h : Matches M st) : M.res = st.fullRes := by
  unfold res GlobalStageState.fullRes op GlobalStageState.fullOp
  rw [show M.diag = st.physDiag from funext h.diag_eq, h.hE]

lemma Matches.A_eq (h : Matches M st) {i : Torus3D L} (hi : i ∈ st.activeSet) :
    M.A i = st.siteA i := by
  obtain ⟨h1, h2, h3, h4⟩ := h.core i
  unfold A GlobalStageState.siteA; rw [h1, h2, h3, h4, h.damp i hi]

lemma Matches.U_eq (h : Matches M st) {i : Torus3D L} (hi : i ∈ st.activeSet) :
    M.U i = st.siteU i := by
  obtain ⟨h1, h2, h3, h4⟩ := h.core i
  unfold U GlobalStageState.siteU; rw [h1, h2, h3, h4, h.damp i hi, h.res_eq]

lemma Matches.W_eq (h : Matches M st) {i j : Torus3D L} (hi : i ∈ st.activeSet)
    (hj : j ∈ st.activeSet) : M.W i j = st.activeOffDiagWnorm i j := by
  unfold W GlobalStageState.activeOffDiagWnorm; rw [h.A_eq hi, h.A_eq hj, h.res_eq]

lemma Matches.activeF_eq (h : Matches M st) (ht : 0 ≤ st.t)
    (i j : {i // i ∈ st.activeSet}) (hij : i ≠ j) :
    st.activeF i j = st.t * M.W i.1 j.1 ^ 2 := by
  rw [h.W_eq i.2 j.2]
  unfold GlobalStageState.activeF GlobalStageState.activeK GlobalStageState.activeOffDiagWnorm
  rw [ite_eq_right hij, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ht, mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg _),
    Real.sq_sqrt (norm_nonneg _)]
  ring

/-- The state-level row fourth sum at clock `κ t` is `κ²` times the physical one at clock `t`. -/
lemma Matches.fourth_eq (h : Matches M st) (ht : 0 ≤ st.t) {κ : ℝ} (hκ : st.t = κ * M.t)
    (i : {i // i ∈ st.activeSet}) : st.activeRowFourthSum i = κ ^ 2 * M.H4 i.1 := by
  unfold GlobalStageState.activeRowFourthSum H4
  rw [h.act_eq, Finset.mul_sum, ← Finset.sum_coe_sort st.activeSet]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · simp [hj]
  · have hj' : j.1 ≠ i.1 := fun hc => hj (Subtype.ext hc)
    rw [ite_eq_right hj, ite_eq_right hj', h.activeF_eq ht i j (Ne.symm hj), hκ]; ring

/-- The state-level weighted defect at clock `κ t` is `κ` times the physical one at clock `t`. -/
lemma Matches.defect_eq (h : Matches M st) (ht : 0 ≤ st.t) {κ : ℝ} (hκ : st.t = κ * M.t)
    (i : {i // i ∈ st.activeSet}) : st.activeWeightedDefect i = κ * M.S2 i.1 := by
  unfold GlobalStageState.activeWeightedDefect S2
  rw [h.act_eq, Finset.mul_sum, ← Finset.sum_coe_sort st.activeSet]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · simp [hj]
  · have hj' : j.1 ≠ i.1 := fun hc => hj (Subtype.ext hc)
    rw [ite_eq_right hj, ite_eq_right hj', h.activeF_eq ht i j (Ne.symm hj), h.U_eq j.2, hκ]; ring

end MassState

/-! ### The two-sided resolvent formula -/

section Resolvent

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- **Two-sided resolvent formula.** -/
theorem resolvent_two_sided {H₁ G G' : Matrix Ω Ω ℂ} {D : Ω → ℂ}
    (hG : H₁ * G = 1) (hG' : (H₁ + Matrix.diagonal D) * G' = 1) :
    G' = G - G * Matrix.diagonal D * G + G * Matrix.diagonal D * G' * Matrix.diagonal D * G := by
  have hGl : G * H₁ = 1 := mul_eq_one_comm.mp hG
  have hGl' : G' * (H₁ + Matrix.diagonal D) = 1 := mul_eq_one_comm.mp hG'
  have h1 : G' = G - G * Matrix.diagonal D * G' := by
    have h : G * ((H₁ + Matrix.diagonal D) * G') = G := by rw [hG', mul_one]
    rw [← mul_assoc, mul_add, hGl, add_mul, one_mul] at h
    exact eq_sub_of_add_eq h
  have h2 : G' = G - G' * Matrix.diagonal D * G := by
    have h : (G' * (H₁ + Matrix.diagonal D)) * G = G := by rw [hGl', one_mul]
    rw [mul_add, add_mul, mul_assoc, hG, mul_one] at h
    exact eq_sub_of_add_eq h
  calc G' = G - G * Matrix.diagonal D * G' := h1
    _ = G - G * Matrix.diagonal D * (G - G' * Matrix.diagonal D * G) := by rw [← h2]
    _ = _ := by rw [mul_sub]; simp only [mul_assoc]; abel

/-- **One-step perturbation bound.** If the diagonal changes only on `S`, by at most `B_D`, and the
new inverse is bounded by `A_out` on `S × S`, then every entry of the change of the inverse is
bounded by the old entries between its endpoints and `S`. No smallness is needed. -/
theorem resolvent_change_le {H₁ G G' : Matrix Ω Ω ℂ} {D : Ω → ℂ} {S : Finset Ω} {B_D A_out : ℝ}
    (hG : H₁ * G = 1) (hG' : (H₁ + Matrix.diagonal D) * G' = 1)
    (hD0 : ∀ i, i ∉ S → D i = 0) (hBD : 0 ≤ B_D) (hD : ∀ i ∈ S, ‖D i‖ ≤ B_D)
    (hA : 0 ≤ A_out) (hpass : ∀ a ∈ S, ∀ b ∈ S, ‖G' a b‖ ≤ A_out) (i j : Ω) :
    ‖G' i j - G i j‖ ≤
      (B_D + B_D ^ 2 * A_out) * ((∑ a ∈ S, ‖G i a‖) * ∑ b ∈ S, ‖G b j‖) := by
  have hentry : G' i j - G i j =
      -(∑ a ∈ S, G i a * D a * G a j) + ∑ a ∈ S, ∑ b ∈ S, G i a * D a * G' a b * D b * G b j := by
    have h := congrFun (congrFun (resolvent_two_sided hG hG') i) j
    have e1 : (G * Matrix.diagonal D * G) i j = ∑ a ∈ S, G i a * D a * G a j := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal]
      exact (Finset.sum_subset (Finset.subset_univ S) fun a _ ha => by rw [hD0 a ha]; ring).symm
    have e2 : (G * Matrix.diagonal D * G' * Matrix.diagonal D * G) i j =
        ∑ a ∈ S, ∑ b ∈ S, G i a * D a * G' a b * D b * G b j := by
      rw [Matrix.mul_apply, Finset.sum_comm]
      rw [← Finset.sum_subset (Finset.subset_univ S) fun b _ hb => by
        rw [Matrix.mul_diagonal, hD0 b hb]; ring]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
      simp only [Matrix.mul_diagonal]
      exact (Finset.sum_subset (Finset.subset_univ S) fun a _ ha => by rw [hD0 a ha]; ring).symm
    rw [Matrix.add_apply, Matrix.sub_apply, e1, e2] at h
    rw [h]; ring
  have hx : ∀ a, 0 ≤ ‖G i a‖ := fun a => norm_nonneg _
  have hy : ∀ b, 0 ≤ ‖G b j‖ := fun b => norm_nonneg _
  have h1 : ‖∑ a ∈ S, G i a * D a * G a j‖ ≤ B_D * ((∑ a ∈ S, ‖G i a‖) * ∑ b ∈ S, ‖G b j‖) := by
    calc ‖∑ a ∈ S, G i a * D a * G a j‖ ≤ ∑ a ∈ S, ‖G i a * D a * G a j‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ S, B_D * (‖G i a‖ * ∑ b ∈ S, ‖G b j‖) := Finset.sum_le_sum fun a ha => by
          rw [norm_mul, norm_mul]
          have hs : ‖G a j‖ ≤ ∑ b ∈ S, ‖G b j‖ :=
            Finset.single_le_sum (f := fun b => ‖G b j‖) (fun b _ => hy b) ha
          calc ‖G i a‖ * ‖D a‖ * ‖G a j‖ ≤ ‖G i a‖ * B_D * ∑ b ∈ S, ‖G b j‖ :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hD a ha) (hx a)) hs (hy a)
                  (mul_nonneg (hx a) hBD)
            _ = _ := by ring
      _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h2 : ‖∑ a ∈ S, ∑ b ∈ S, G i a * D a * G' a b * D b * G b j‖ ≤
      B_D ^ 2 * A_out * ((∑ a ∈ S, ‖G i a‖) * ∑ b ∈ S, ‖G b j‖) := by
    calc ‖∑ a ∈ S, ∑ b ∈ S, G i a * D a * G' a b * D b * G b j‖
        ≤ ∑ a ∈ S, ∑ b ∈ S, ‖G i a * D a * G' a b * D b * G b j‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
      _ ≤ ∑ a ∈ S, ∑ b ∈ S, B_D ^ 2 * A_out * (‖G i a‖ * ‖G b j‖) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => by
            rw [norm_mul, norm_mul, norm_mul, norm_mul]
            calc ‖G i a‖ * ‖D a‖ * ‖G' a b‖ * ‖D b‖ * ‖G b j‖
                ≤ ‖G i a‖ * B_D * A_out * B_D * ‖G b j‖ := by
                  refine mul_le_mul_of_nonneg_right ?_ (hy b)
                  refine mul_le_mul ?_ (hD b hb) (norm_nonneg _)
                    (mul_nonneg (mul_nonneg (hx a) hBD) hA)
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (hD a ha) (hx a)) (hpass a ha b hb)
                    (norm_nonneg _) (mul_nonneg (hx a) hBD)
              _ = _ := by ring
      _ = _ := by
          simp only [← Finset.mul_sum]; rw [← Finset.sum_mul]
  rw [hentry]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  linarith

end Resolvent

end

end Anderson3D.GapALegal
