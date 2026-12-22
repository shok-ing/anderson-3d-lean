import Anderson3D.GapALegalFormBox
import Anderson3D.GapALRec

/-!
# Part A, O1: the energy record of one tile, summed over its steps

* `StepW T e st st' w`: `w` are the weights of the energy record of one step from `st` to `st'`:
  zero for an idle step, otherwise the weights `stepW` inside `localLIncrement`.
* `rawL_sum`: at every prefix of a trial the raw record `rawL` is the graph Laplacian of the sum of
  the step weights, and the sum of the step forms is the form of `rawL`.
* `rec_form_le`: at a prefix which is `LNGood` the sum of the step forms is at most
  `(1/2) t^{a_*/2}` times the massless energy.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPre
open Anderson3D.GapAL Anderson3D.GapA.Exec Anderson3D.GapALegal
open AndersonTools
open scoped Matrix

noncomputable section

section Form

variable {ι κ : Type*} [Fintype ι]

lemma gForm_sum (s : Finset κ) (w : κ → ι → ι → ℝ) (f : ι → ℂ) :
    gForm (fun a b => ∑ k ∈ s, w k a b) f = ∑ k ∈ s, gForm (w k) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gForm_zero f
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih, ← gForm_add]
    exact congrArg (fun w => gForm w f) (funext fun a => funext fun b => Finset.sum_insert hk)

end Form

lemma lapC_zero' {D : ℕ} : lapC (fun _ _ : Fin D => (0 : ℝ)) = 0 := by
  ext a b; simp [lapC, TrialUpdates.graphLaplacian]

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Weights of the energy record of one step. -/
def StepW (T : TileConfig P H s l) (e : Torus3D H.L → ℝ) (st st' : TileExecState P H T)
    (w : PortIdx T → PortIdx T → ℝ) : Prop :=
  (ofExec T st' = ofExec T st ∧ st'.recL = st.recL ∧ w = fun _ _ => 0) ∨
    ∃ pre V Z, StepData st pre V Z ∧ ExecOK T pre ∧ SlotInv T e pre ∧
      ofExec T st' = ofExec T pre ∧ st'.recL = st.recL + localLIncrement T st pre V ∧
      w = stepW T st pre V

lemma execOK_symm (hL : 3 ≤ H.L) {T : TileConfig P H s l} {st : TileExecState P H T}
    (h : ExecOK T st) : st.fullGᵀ = st.fullG := by
  rw [← ofExec_res h.hHG]
  ext a b; exact (ofExec T st).res_symm hL b a

lemma rawL_congr {T : TileConfig P H s l} {st st' : TileExecState P H T} (h : st'.recL = st.recL) :
    rawL T st' = rawL T st := by unfold rawL; rw [h]

/-- One step adds its weights to the raw record, and they are symmetric. -/
theorem StepW.raw (hL : 3 ≤ H.L) {T : TileConfig P H s l} {e : Torus3D H.L → ℝ}
    {st st' : TileExecState P H T} {w : PortIdx T → PortIdx T → ℝ} (h : StepW T e st st' w)
    (hO : ExecOK T st) (hI : SlotInv T e st) :
    rawL T st' = rawL T st + lapC w ∧ ∀ a b, w b a = w a b := by
  rcases h with ⟨-, h1, rfl⟩ | ⟨pre, V, Z, hZ, hOp, -, -, h1, rfl⟩
  · refine ⟨?_, fun _ _ => rfl⟩
    rw [rawL_congr h1, lapC_zero', add_zero]
  · refine ⟨?_, recW2_symm (portW_symm (execOK_symm hL hO)) (portW_symm (execOK_symm hL hOp))
      (fun a ha => ha.2) ?_⟩
    · unfold stepW
      rw [← rawL_advance (A_pass := 0) st pre V fun _ _ => true]
      exact rawL_congr h1
    · intro a c hac
      by_cases hc : c ∈ V
      · exact Or.inr hc
      · refine Or.inl ⟨?_, hc⟩
        rw [hZ.mass, ite_eq_right hc]
        exact lt_of_le_of_ne (hI.mass2_nn c) fun h0 => hac (portW_zero (Or.inr h0.symm))

section Trial

variable {c : FarConst} {T : TileConfig P H s l} {st0 : GlobalStageState H.L}
  {mass0 : Torus3D H.L → ℝ} {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}
  {base : Torus3D H.L → ℂ} {kM : ℕ}

/-- **The energy record of a tile telescopes**, for given step weights. -/
theorem rawL_sum_of (hL : 3 ≤ H.L) (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM)
    {W : ℕ → PortIdx T → PortIdx T → ℝ}
    (hW : ∀ k < kM, StepW T mass0 (runTileFreeM T st0 mass0 σ₀ A_pass k ω)
        (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω) (W k)) :
    ∀ k ≤ kM, RawLap T (runTileFreeM T st0 mass0 σ₀ A_pass k ω) ∧
        rawL T (runTileFreeM T st0 mass0 σ₀ A_pass k ω) =
          lapC (fun a b => ∑ j ∈ Finset.range k, W j a b) ∧
        ∀ f, (Traces.cInner f (rawL T (runTileFreeM T st0 mass0 σ₀ A_pass k ω) *ᵥ f)).re =
          ∑ j ∈ Finset.range k, gForm (W j) f := by
  have key : ∀ k ≤ kM, rawL T (runTileFreeM T st0 mass0 σ₀ A_pass k ω) =
      lapC (fun a b => ∑ j ∈ Finset.range k, W j a b) ∧
      ∀ a b, ∑ j ∈ Finset.range k, W j b a = ∑ j ∈ Finset.range k, W j a b := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, fun _ _ => by simp⟩
      have h0 : (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω).recL = 0 := rfl
      simp only [Finset.range_zero, Finset.sum_empty, lapC_zero']
      unfold rawL; dsimp only; rw [h0]; simp
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨h3, h4⟩ := (hW k hk).raw hL (h.ok k (Nat.le_of_succ_le hk))
        (slotInv_run (ω := ω) (σ₀ := σ₀) (A_pass := A_pass) h.slot_one h.two
          ((Nat.le_of_succ_le hk).trans h.le) (h.no_alarm k (Nat.le_of_succ_le hk)))
      refine ⟨?_, fun a b => ?_⟩
      · rw [h3, h1, ← lapC_add']
        exact congrArg lapC (funext fun a => funext fun b => (Finset.sum_range_succ _ _).symm)
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, h2, h4]
  intro k hk
  obtain ⟨h1, h2⟩ := key k hk
  refine ⟨⟨?_, ?_⟩, h1, fun f => ?_⟩
  · rw [h1]; exact lapC_isHermitian h2
  · rw [h1]; exact lapC_one _
  · rw [h1, cInner_lapC h2, Complex.ofReal_re, ← gForm_sum]; rfl

/-- **The energy record of a tile telescopes.** -/
theorem rawL_sum (hL : 3 ≤ H.L) (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM) :
    ∃ W : ℕ → PortIdx T → PortIdx T → ℝ,
      (∀ k < kM, StepW T mass0 (runTileFreeM T st0 mass0 σ₀ A_pass k ω)
        (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω) (W k)) ∧
      ∀ k ≤ kM, RawLap T (runTileFreeM T st0 mass0 σ₀ A_pass k ω) ∧
        rawL T (runTileFreeM T st0 mass0 σ₀ A_pass k ω) =
          lapC (fun a b => ∑ j ∈ Finset.range k, W j a b) ∧
        ∀ f, (Traces.cInner f (rawL T (runTileFreeM T st0 mass0 σ₀ A_pass k ω) *ᵥ f)).re =
          ∑ j ∈ Finset.range k, gForm (W j) f := by
  have hex : ∀ k, ∃ w, k < kM → StepW T mass0 (runTileFreeM T st0 mass0 σ₀ A_pass k ω)
      (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω) w := fun k => by
    by_cases hk : k < kM
    · rcases trial_step_cases h hk with ⟨h1, -, h3⟩ | ⟨pre, V, Z, h1, h2, h3, h4, -, h6, -⟩
      · exact ⟨_, fun _ => Or.inl ⟨h1, h3, rfl⟩⟩
      · exact ⟨_, fun _ => Or.inr ⟨pre, V, Z, h1, h2, h3, h4, h6, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose W hW using hex
  exact ⟨W, hW, rawL_sum_of hL h hW⟩

/-- **Bound of the summed step forms** at every prefix with small second record. -/
theorem rec_form_le (hL : 3 ≤ H.L) (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM) :
    ∃ W : ℕ → PortIdx T → PortIdx T → ℝ,
      (∀ k < kM, StepW T mass0 (runTileFreeM T st0 mass0 σ₀ A_pass k ω)
        (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω) (W k)) ∧
      ∀ k ≤ kM, LNGood T (runTileFreeM T st0 mass0 σ₀ A_pass k ω) → ∀ f v,
        |∑ j ∈ Finset.range k, gForm (W j) f| ≤
          (1 / 2 : ℝ) * T.t ^ (Freedman.aStarPar / 2) * tEnergy T f v := by
  obtain ⟨W, h1, h2⟩ := rawL_sum hL h
  refine ⟨W, h1, fun k hk hg f v => ?_⟩
  obtain ⟨h3, -, h4⟩ := h2 k hk
  rw [← h4 f]; exact rawForm_le_of_good T h3 hg f v

end Trial

end

end Anderson3D.GapALegalForm
