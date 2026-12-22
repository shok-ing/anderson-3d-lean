import Anderson3D.GapAPreStep

/-!
# Part A, prestates: the matrix identities along a tile

`MatCore st`: `fullG` is the inverse of the current physical operator, it is symmetric, `sqrtA` is a
square root of `tileSiteA` on the active set, the masses are nonnegative and vanish off the active
set. `matCore_step`: every step of one of the shapes of `StepShape` preserves `MatCore`, for
arbitrary replies, as long as the state is ready (`StepReady`: the denominators of the update do not
vanish and the cascade shift is small).
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- The exact matrix identities of a tile state. -/
structure MatCore (st : TileExecState P H T) : Prop where
  inv : tilePhysOp T st * st.fullG = 1
  symm : st.fullGᵀ = st.fullG
  sqA : ∀ i ∈ st.curSt.activeSet, st.sqrtA i * st.sqrtA i = tileSiteA T st i
  mass_nn : ∀ i, 0 ≤ st.portMass i
  mass_term : ∀ i, i ∉ st.curSt.activeSet → st.portMass i = 0

/-- Operators of two states at the same energy have the same off-diagonal part. -/
lemma tilePhysOp_offDiag (st st' : TileExecState P H T) (hE : st'.curSt.E = st.curSt.E)
    {i j : Torus3D H.L} (hij : i ≠ j) : tilePhysOp T st' i j = tilePhysOp T st i j := by
  simp [tilePhysOp, hij, hE]

/-- **Symmetry survives any change of the diagonal**: the operator is the inverse of a symmetric
matrix, hence symmetric, and so are the new operator and its inverse. -/
lemma symm_of_inv {st st' : TileExecState P H T} (hE : st'.curSt.E = st.curSt.E)
    (hinv : tilePhysOp T st * st.fullG = 1) (hsym : st.fullGᵀ = st.fullG)
    (hinv' : tilePhysOp T st' * st'.fullG = 1) : st'.fullGᵀ = st'.fullG := by
  have hop : (tilePhysOp T st)ᵀ = tilePhysOp T st := by
    have h1 : st.fullG * (tilePhysOp T st)ᵀ = 1 := by
      have := congrArg Matrix.transpose hinv
      rwa [Matrix.transpose_mul, hsym, Matrix.transpose_one] at this
    calc (tilePhysOp T st)ᵀ = (tilePhysOp T st * st.fullG) * (tilePhysOp T st)ᵀ := by
          rw [hinv, Matrix.one_mul]
      _ = tilePhysOp T st := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  have hop' : (tilePhysOp T st')ᵀ = tilePhysOp T st' := by
    ext i j
    rw [Matrix.transpose_apply]
    by_cases hij : i = j
    · rw [hij]
    · rw [tilePhysOp_offDiag st st' hE (Ne.symm hij), tilePhysOp_offDiag st st' hE hij]
      exact congrFun (congrFun hop i) j
  have h2 : st'.fullGᵀ * tilePhysOp T st' = 1 := by
    have := congrArg Matrix.transpose hinv'
    rwa [Matrix.transpose_mul, hop', Matrix.transpose_one] at this
  calc st'.fullGᵀ = st'.fullGᵀ * (tilePhysOp T st' * st'.fullG) := by rw [hinv', Matrix.mul_one]
    _ = st'.fullG := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

/-- `MatCore` only reads the site data, the masses, `sqrtA` and `fullG`. -/
lemma MatCore.congr {st st' : TileExecState P H T} (h : MatCore st)
    (h1 : st'.curSt = st.curSt) (h2 : st'.portMass = st.portMass) (h3 : st'.sqrtA = st.sqrtA)
    (h4 : st'.fullG = st.fullG) : MatCore st' := by
  have hop : tilePhysOp T st' = tilePhysOp T st := by
    unfold tilePhysOp tilePhysDiag; rw [h1, h2]
  have hA : ∀ i, tileSiteA T st' i = tileSiteA T st i := by
    intro i; unfold tileSiteA; rw [h1, h2]
  refine ⟨by rw [hop, h4]; exact h.inv, by rw [h4]; exact h.symm, fun i hi => ?_,
    fun i => by rw [h2]; exact h.mass_nn i, fun i hi => ?_⟩
  · rw [h3, hA]; exact h.sqA i (h1 ▸ hi)
  · rw [h2]; exact h.mass_term i (h1 ▸ hi)

/-- **Conditions under which the next step is a legitimate rank-one or cascade update.** They are
about the state before the step and hold for every reply. -/
structure StepReady (st : TileExecState P H T) : Prop where
  nodup : st.remSlots.Nodup
  /-- An unprocessed active slot has mass `1`. -/
  mass_rem : ∀ x ∈ st.remSlots, x ∈ st.curSt.activeSet → st.portMass x = 1
  cons_rem : ∀ x ∈ st.remSlots, (st.curSt.site x).kind = .coupled →
    (st.curSt.site x).a ^ 2 + T.t = Replay.lambdaSq P.σ P.q H.m
  /-- In an all-auxiliary tile no active slot is coupled. -/
  allAux : T.allAux = true → ∀ x ∈ st.remSlots, (st.curSt.site x).kind ≠ .coupled
  ell_pos : ∀ x ∈ st.remSlots, (st.curSt.site x).kind = .auxiliary → 0 < (st.curSt.site x).ℓ
  den_cpl : ∀ x ∈ st.remSlots, (st.curSt.site x).kind = .coupled → ∀ f : Bool,
    1 - ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).2.2.1 : ℂ) *
      (st.curSt.site x).rExact ≠ 0 ∧
    1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).2.2.1 : ℂ) *
      tileDiagU T st x ≠ 0
  den_aux : ∀ x ∈ st.remSlots, (st.curSt.site x).kind = .auxiliary → ∀ ξ : Bool,
    1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
      ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) *
      tilePhysW T st x x ≠ 0
  sqA_ne : ∀ i ∈ st.curSt.activeSet, st.sqrtA i ≠ 0
  /-- A completed cascade changes the diagonal by a small amount in total. -/
  casc : T.allAux = false → ∀ x ∈ st.remSlots, (st.curSt.site x).kind = .coupled →
    ∀ fin : Torus3D H.L → Bool, (casc st x fin).aborted = false →
    ∃ C_G : ℝ, 0 ≤ C_G ∧
      (∀ a ∈ (casc st x fin).queried, ∀ b ∈ (casc st x fin).queried, ‖st.fullG a b‖ ≤ C_G) ∧
      C_G * ∑ z : {z // z ∈ (casc st x fin).queried},
        ‖((P.σ * Anderson3D.signVal (fin z.1) : ℝ) : ℂ) - tilePhysDiag T st z.1‖ ≤ 1 / 2

lemma mem_active_of_ne {st : TileExecState P H T} {x : Torus3D H.L}
    (h : (st.curSt.site x).kind ≠ .terminal) : x ∈ st.curSt.activeSet := by
  simp [GlobalStageState.activeSet, h]

/-- The sites queried by a cascade are active. -/
lemma casc_sub_active (st : TileExecState P H T) (x : Torus3D H.L) (fin : Torus3D H.L → Bool)
    (hx : x ∈ st.curSt.activeSet) : (casc st x fin).queried ⊆ st.curSt.activeSet := by
  intro z hz
  rcases (bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) _ _ _ x).1 z hz with h | h
  · exact h ▸ hx
  · exact (Finset.mem_sdiff.mp h).1

/-- Active set after a single-site update that keeps the kind. -/
lemma active_single (st : TileExecState P H T) (x : Torus3D H.L) (sd : SiteData)
    (hk : sd.kind = (st.curSt.site x).kind) (i : Torus3D H.L) :
    (if i = x then sd else st.curSt.site i : SiteData).kind = (st.curSt.site i).kind := by
  split_ifs with h
  · rw [h, hk]
  · rfl

/-- **The matrix identities survive every step from a ready state.** -/
theorem matCore_step {A_pass : ℝ} {st st' : TileExecState P H T} (hsh : StepShape A_pass st st')
    (hc : MatCore st) (hr : StepReady st) : MatCore st' := by
  cases hsh with
  | skip i sl rc hsl hact h => subst h; exact hc.congr rfl rfl rfl rfl
  | aux x ξ rc hx hk ha h =>
    subst h
    have hxa := mem_active_of_ne hk
    have hka : (st.curSt.site x).kind = .auxiliary := by
      rcases ha with h' | h'
      · exact h'
      · cases hkk : (st.curSt.site x).kind with
        | auxiliary => rfl
        | terminal => exact absurd hkk hk
        | coupled => exact absurd hkk (hr.allAux h' x hx)
    have hex := tile_aux_step_exact T st x hx hr.nodup hxa hka (hr.mass_rem x hx hxa)
      (hr.ell_pos x hx hka) hc.inv hc.symm hc.sqA ξ (hr.den_aux x hx hka ξ)
    refine MatCore.congr (st := preAux st x ξ rc) ⟨hex.1, ?_, hex.2.1, fun i => ?_, fun i hi => ?_⟩
      rfl rfl rfl rfl
    · exact symm_of_inv (st := st) rfl hc.inv hc.symm hex.1
    · change 0 ≤ (if i = x then P.q else st.portMass i)
      split_ifs
      · exact P.hq0.le
      · exact hc.mass_nn i
    · have hkk := active_single st x (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).1 rfl i
      have hia : i ∉ st.curSt.activeSet := fun h' => hi (by
        simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at h' ⊢
        exact fun h'' => h' (hkk ▸ h''))
      change (if i = x then P.q else st.portMass i) = 0
      rw [ite_eq_right (fun h' : i = x => hia (by rw [h']; exact hxa))]
      exact hc.mass_term i hia
  | cpl x f rc hx hk ha h =>
    subst h
    have hxa : x ∈ st.curSt.activeSet := mem_active_of_ne (by rw [hk]; decide)
    have hex := tile_coupled_step_exact T st x hx hr.nodup hxa hk (hr.mass_rem x hx hxa)
      (hr.cons_rem x hx hk) hc.inv hc.symm hc.sqA f (hr.den_cpl x hx hk f).1 (hr.den_cpl x hx hk f).2
    refine MatCore.congr (st := preCpl st x f rc) ⟨hex.1, ?_, hex.2.1, fun i => ?_, fun i hi => ?_⟩
      rfl rfl rfl rfl
    · exact symm_of_inv (st := st) rfl hc.inv hc.symm hex.1
    · change 0 ≤ (if i = x then P.q else st.portMass i)
      split_ifs
      · exact P.hq0.le
      · exact hc.mass_nn i
    · have hkk := active_single st x
        (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).1 rfl i
      have hia : i ∉ st.curSt.activeSet := fun h' => hi (by
        simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at h' ⊢
        exact fun h'' => h' (hkk ▸ h''))
      change (if i = x then P.q else st.portMass i) = 0
      rw [ite_eq_right (fun h' : i = x => hia (by rw [h']; exact hxa))]
      exact hc.mass_term i hia
  | casc x fin rc far hx hk ha hlate hab h =>
    subst h
    have hxa : x ∈ st.curSt.activeSet := mem_active_of_ne (by rw [hk]; decide)
    have hZ := casc_sub_active st x fin hxa
    obtain ⟨C_G, hCG, hG, hsm⟩ := hr.casc ha x hx hk fin hab
    have hex := tile_cascade_step_exact st (casc st x fin).queried fin hCG (by norm_num)
      (by norm_num) hc.inv hG (fun z hz => hr.sqA_ne z (hZ hz)) hZ hc.mass_nn hsm
    have hact : (preCasc st x fin rc).curSt.activeSet =
        st.curSt.activeSet \ (casc st x fin).queried := hex.2.2.1
    refine MatCore.congr (st := preCasc st x fin rc) ⟨hex.2.1, ?_, fun i hi => ?_, fun i => ?_,
      fun i hi => ?_⟩ rfl rfl rfl rfl
    · exact symm_of_inv (st := st) rfl hc.inv hc.symm hex.2.1
    · rw [hact] at hi
      obtain ⟨hia, hiZ⟩ := Finset.mem_sdiff.mp hi
      have hA : tileSiteA T (preCasc st x fin rc) i = tileSiteA T st i := by
        unfold tileSiteA preCasc cascSite
        simp only [hiZ, ↓reduceIte]
      rw [hA]; exact hc.sqA i hia
    · change 0 ≤ (if i ∈ (casc st x fin).queried then 0 else st.portMass i)
      split_ifs
      · exact le_rfl
      · exact hc.mass_nn i
    · change (if i ∈ (casc st x fin).queried then 0 else st.portMass i) = 0
      split_ifs with hiZ
      · rfl
      · refine hc.mass_term i fun hia => hi ?_
        rw [hact]; exact Finset.mem_sdiff.mpr ⟨hia, hiZ⟩

end

end Anderson3D.OrdinaryTile.GapAPre
