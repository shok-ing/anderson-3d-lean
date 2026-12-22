import Anderson3D.GapAPassPre

/-!
# Part A, prestates: the field `hSharp_full` needs a support condition

`hSharp_full` ranges over all neutral vectors `z` on the two-port set of every active site. A site
outside `remSlots` has only one port: its first port has weight `0`. If `z` is not zero there, the dual
functional is not bounded above. So `TilePrestateCondK` is false at every state with an active site
outside the remaining slots (`not_prestateK`), and a hypothesis that asks for it at every
unstopped prefix cannot be met. The proof uses existing ports only.

`SharpFull` is the field with the missing condition `P2 a = 0 → z a = 0`.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators
open Anderson3D Anderson3D.StageState
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- A port without edges on which `z` does not vanish makes the dual functional unbounded. -/
lemma dual_unbounded {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (A : Ω → Ω → ℝ) (z : Ω → ℂ) (a : Ω)
    (h1 : ∀ b, A a b = 0) (h2 : ∀ b, A b a = 0) (hz : (z a).re = 1) (X : ℝ)
    (hX : ∀ f : Ω → ℝ, 2 * (∑ b, (z b).re * f b) - Replay.dirichletForm A f ≤ X) : False := by
  have h := hX fun b => if b = a then |X| + 1 else 0
  have h3 : ∑ b, (z b).re * (if b = a then |X| + 1 else 0) = |X| + 1 := by
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ a fun b => (z b).re * (|X| + 1), ite_eq_left (Finset.mem_univ a),
      hz, one_mul]
  have h4 : Replay.dirichletForm A (fun b => if b = a then |X| + 1 else 0) = 0 := by
    unfold Replay.dirichletForm
    rw [Finset.sum_eq_zero, mul_zero]
    intro b _
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hb : b = a
    · rw [hb, h1, zero_mul]
    · by_cases hc : c = a
      · rw [hc, h2, zero_mul]
      · simp [hb, hc]
  rw [h3, h4] at h
  linarith [le_abs_self X, abs_nonneg X]

/-- **`TilePrestateCondK` fails at every state with an active site outside `remSlots`.** -/
theorem not_prestateK {K : Finset (Torus3D H.L)} {A_pass C_pre : ℝ} {st : TileExecState P H T}
    {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) (hr : i ∉ st.remSlots) :
    ¬ TilePrestateCondK P H T K A_pass C_pre st := by
  intro h
  let x : {i : Torus3D H.L // i ∈ st.curSt.activeSet} := ⟨i, hi⟩
  obtain ⟨X, hX, -⟩ := h.hSharp_full
    (fun p => (if p = Sum.inl x then 1 else 0) - (if p = Sum.inr x then 1 else 0)) (by
      rw [Finset.sum_sub_distrib]; simp)
  refine dual_unbounded _ _ (Sum.inl x) ?_ ?_ ?_ X hX
  · intro b; simp [x, hr]
  · intro b; simp [x, hr]
  · simp

/-- The same for the condition over `K_0`. -/
theorem not_prestateP {A_pass C_pre : ℝ} {st : TileExecState P H T}
    {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) (hr : i ∉ st.remSlots) :
    ¬ TilePrestateCondP P H T A_pass C_pre st := fun h => not_prestateK hi hr h.toK0

/-- **The sharp two-port comparison on existing ports.** -/
def SharpFull (T : TileConfig P H s l) (C_pre : ℝ) (st : TileExecState P H T) : Prop :=
  let Ω := {i : Torus3D H.L // i ∈ st.curSt.activeSet}
  let b2 : Ω ⊕ Ω → ℝ := fun p => match p with
    | .inl i => if i.1 ∈ st.remSlots then P.w else 0
    | .inr i => if i.1 ∈ st.remSlots then P.q else st.portMass i.1
  let p_site : Ω → ℝ := fun i => TrialUpdates.pSite (st.curSt.site i.1).rExact (tileSiteA T st i.1)
  let P2 : Ω ⊕ Ω → ℝ := fun p => Real.sqrt (b2 p) * p_site (Sum.elim id id p)
  let F2 : Ω ⊕ Ω → Ω ⊕ Ω → ℝ := fun u v =>
    Real.sqrt (b2 u) * Real.sqrt (b2 v) * ‖tilePhysH T st (Sum.elim id id u).1 (Sum.elim id id v).1‖ ^ 2
  let A2 : Ω ⊕ Ω → Ω ⊕ Ω → ℝ := fun u v => P2 u * F2 u v * P2 v
  ∀ z : Ω ⊕ Ω → ℂ, (∀ a, P2 a = 0 → z a = 0) → ∑ a : Ω ⊕ Ω, z a = 0 →
    let z_push : Torus3D H.L → ℂ := fun x =>
      if hx : x ∈ st.curSt.activeSet then z (.inl ⟨x, hx⟩) + z (.inr ⟨x, hx⟩) else 0
    ∃ X_z : ℝ,
      (∀ f : Ω ⊕ Ω → ℝ,
        2 * (∑ a : Ω ⊕ Ω, (z a).re * f a) - Replay.dirichletForm A2 f ≤ X_z) ∧
      X_z ≤ (1 + C_pre * T.t ^ Freedman.kPar) *
          (∑ a : Ω ⊕ Ω, if P2 a = 0 then 0 else (P2 a)⁻¹ ^ 2 * ‖z a‖ ^ 2) +
        C_pre * T.t * TrialUpdates.torusInvLap H.L z_push

end

end Anderson3D.OrdinaryTile.GapAPre
