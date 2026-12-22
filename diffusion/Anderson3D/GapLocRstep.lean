import Anderson3D.GapLocBox
import Anderson3D.GapLocIter

/-!
# Stored reset, part 2: one step

* `boxRes_eq`: `boxRes` with unit masses is the inverse on the trimmed box.
* `EnvEq`: two states with the same clock, kinds, potentials and `ℓ`.
* `resetBoxMap_congr`: the box half-step reads `r` only on its box.
* `box_step_close`: the box half-step at the energy of `st` against the exact half-step at the energy
  of `S`.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.GapALegal Anderson3D.GapCRow
open Anderson3D.SweepReset Anderson3D.OrdinaryTile Anderson3D.GapA.Exec AndersonTools

noncomputable section

variable {L : ℕ} [NeZero L]

/-- The state with the vector `r` in place of `rExact`. -/
def withR (st : GlobalStageState L) (r : Torus3D L → ℂ) : GlobalStageState L :=
  { st with site := fun i => { st.site i with rExact := r i } }

lemma withR_trim (B : Finset (Torus3D L)) (st : GlobalStageState L) (r : Torus3D L → ℂ) :
    trimBox B (withR st r) = trimBox B st := rfl

lemma mem_active_iff {st : GlobalStageState L} {i : Torus3D L} :
    i ∈ st.activeSet ↔ (st.site i).kind ≠ .terminal := by simp [GlobalStageState.activeSet]

lemma physDiag_active {st : GlobalStageState L} {i : Torus3D L} (h : i ∈ st.activeSet) :
    st.physDiag i = ((st.site i).a : ℂ) - (st.t : ℂ) * (st.site i).rExact := by
  have := mem_active_iff.1 h
  unfold GlobalStageState.physDiag
  cases hk : (st.site i).kind <;> simp_all

lemma physDiag_terminal {st : GlobalStageState L} {i : Torus3D L} (h : i ∉ st.activeSet) :
    st.physDiag i = ((st.site i).a : ℂ) := by
  have : (st.site i).kind = .terminal := by by_contra h'; exact h (mem_active_iff.2 h')
  unfold GlobalStageState.physDiag; rw [this]

lemma mixedOp_one (st : GlobalStageState L) : mixedOp st.t st (fun _ => 1) = st.fullOp := by
  unfold mixedOp GlobalStageState.fullOp
  congr 3
  funext i
  unfold mixedDiag GlobalStageState.physDiag
  cases (st.site i).kind <;> simp

/-- The stored box inverse is the inverse on the trimmed box, extended by zero. -/
theorem boxRes_eq (hL : 3 ≤ L) (B : Finset (Torus3D L)) (st : GlobalStageState L) :
    boxRes B st.t st (fun _ => 1) = cutExt (trimBox B st) st.physDiag st.E := by
  have h1 : (mixedOp st.t st (fun _ => 1)).submatrix (Subtype.val : {x // x ∈ trimBox B st} → _)
      Subtype.val = cutSchrodingerMat L (trimBox B st) st.physDiag st.E := by
    rw [mixedOp_one, fullOp_eq_latOp hL]
    ext i j
    simp only [Matrix.submatrix_apply, latOp, cutSchrodingerMat, Subtype.ext_iff]
  funext i j
  unfold boxRes cutExt
  rw [h1]

/-- Same clock, kinds, potentials and `ℓ`. -/
structure EnvEq (S st : GlobalStageState L) : Prop where
  t : st.t = S.t
  kind : ∀ i, (st.site i).kind = (S.site i).kind
  a : ∀ i, (st.site i).a = (S.site i).a
  l : ∀ i, (st.site i).ℓ = (S.site i).ℓ

namespace EnvEq

variable {S st : GlobalStageState L} (h : EnvEq S st)
include h

lemma active : st.activeSet = S.activeSet := by
  ext i; rw [mem_active_iff, mem_active_iff, h.kind]

lemma terminal : st.terminalSet = S.terminalSet := by
  rw [st.terminalSet_eq_compl_activeSet, S.terminalSet_eq_compl_activeSet, h.active]

lemma trim (B : Finset (Torus3D L)) : trimBox B st = trimBox B S := by
  unfold trimBox; rw [h.terminal]

lemma diag (r : Torus3D L → ℂ) : (withR st r).physDiag = (withR S r).physDiag := by
  funext i
  unfold GlobalStageState.physDiag withR
  dsimp only
  rw [h.kind i, h.a i, h.t]

end EnvEq

/-- The box half-step with the inverse written with `withR`. -/
lemma resetBoxMap_eq (B : Torus3D L → Finset (Torus3D L)) (st : GlobalStageState L)
    (r : Torus3D L → ℂ) (x : Torus3D L) : resetBoxMap B st r x =
    (match (st.site x).kind with
    | .terminal => r x
    | .coupled => r x + (1 / 2 : ℂ) * Replay.A_coupled (st.site x).a st.t (r x) *
        Replay.U_coupled (st.site x).a st.t (r x) (boxRes (B x) st.t (withR st r) (fun _ => 1) x x)
    | .auxiliary => r x + (1 / 2 : ℂ) * ((st.site x).ℓ : ℂ) *
        Replay.U_aux (st.site x).ℓ (r x) (boxRes (B x) st.t (withR st r) (fun _ => 1) x x)) := rfl

lemma boxRes_withR (hL : 3 ≤ L) (B : Finset (Torus3D L)) (st : GlobalStageState L) (r : Torus3D L → ℂ) :
    boxRes B st.t (withR st r) (fun _ => 1) = cutExt (trimBox B st) (withR st r).physDiag st.E :=
  boxRes_eq hL B (withR st r)

/-- The box half-step reads `r` at the site and on its box. -/
theorem resetBoxMap_congr (hL : 3 ≤ L) (B : Torus3D L → Finset (Torus3D L)) (st : GlobalStageState L)
    {r r' : Torus3D L → ℂ} {x : Torus3D L} (hx : r x = r' x) (h : ∀ v ∈ B x, r v = r' v) :
    resetBoxMap B st r x = resetBoxMap B st r' x := by
  have hG : boxRes (B x) st.t (withR st r) (fun _ => 1) = boxRes (B x) st.t (withR st r') (fun _ => 1) := by
    rw [boxRes_withR hL, boxRes_withR hL]
    have hm : cutSchrodingerMat L (trimBox (B x) st) (withR st r).physDiag st.E =
        cutSchrodingerMat L (trimBox (B x) st) (withR st r').physDiag st.E := by
      ext i j
      have hi : (withR st r).physDiag i.1 = (withR st r').physDiag i.1 := by
        have := h i.1 (trimBox_sub _ _ i.2)
        unfold GlobalStageState.physDiag withR; dsimp only; rw [this]
      unfold cutSchrodingerMat; rw [hi]
    funext i j; unfold cutExt; rw [hm]
  rw [resetBoxMap_eq, resetBoxMap_eq, hG, hx]

lemma resetBoxMap_terminal (B : Torus3D L → Finset (Torus3D L)) (st : GlobalStageState L)
    (r : Torus3D L → ℂ) {x : Torus3D L} (hx : x ∉ st.activeSet) : resetBoxMap B st r x = r x := by
  have : (st.site x).kind = .terminal := by by_contra h'; exact hx (mem_active_iff.2 h')
  rw [resetBoxMap_eq, this]

/-- Extension of a vector on the active sites by the old stored values. -/
def extR (st : GlobalStageState L) (w : {i // i ∈ st.activeSet} → ℂ) (r₀ : Torus3D L → ℂ) : Torus3D L → ℂ :=
  fun x => if hx : x ∈ st.activeSet then w ⟨x, hx⟩ else r₀ x

/-- Exact diagonal entry as the entry of the lattice inverse of `withR`. -/
lemma matG_eq_withR (hL3 : 3 ≤ L) {S : GlobalStageState L}
    (ht : 0 < S.t) (hℓ : ∀ i ∈ S.activeSet, 0 < (S.site i).ℓ) (hTT : IsUnit (termBlockReal S).det)
    (r₀ : Torus3D L → ℂ) (w : {i // i ∈ S.activeSet} → ℂ) (hwpos : ∀ i, 0 < (w i).im)
    (i j : {i // i ∈ S.activeSet}) :
    (withR S (extR S w r₀)).fullRes i.1 j.1 = (stageResetParams S ht hℓ hTT).matG w i j := by
  have hbr := (updateActiveR_schur_bridge hL3 S ht hℓ hTT w (fun i => (S.site i.1).rStored) hwpos).2.2.1 i j
  rw [← hbr]
  have hd : (updateActiveR S w fun i => (S.site i.1).rStored).physDiag = (withR S (extR S w r₀)).physDiag := by
    funext i
    by_cases hi : i ∈ S.activeSet
    · have h1 : i ∈ (updateActiveR S w fun i => (S.site i.1).rStored).activeSet := hi
      have h2 : i ∈ (withR S (extR S w r₀)).activeSet := hi
      rw [physDiag_active h1, physDiag_active h2, updateActiveR_rExact S _ _ i hi]
      have h3 : ((withR S (extR S w r₀)).site i).rExact = w ⟨i, hi⟩ := dite_eq_left hi
      rw [h3]; rfl
    · have h1 : i ∉ (updateActiveR S w fun i => (S.site i.1).rStored).activeSet := hi
      have h2 : i ∉ (withR S (extR S w r₀)).activeSet := hi
      rw [physDiag_terminal h1, physDiag_terminal h2]; rfl
  unfold GlobalStageState.fullRes GlobalStageState.fullOp
  rw [hd]; rfl

/-- **Diagonal entries of the box inverse and of the lattice inverse.**  `S` carries the exact energy,
`st` the representative energy; the cuts are those of the box of `x` at `r₀`. -/
theorem box_diag_close {kf : Factor} (hL3 : 3 ≤ L) {S st : GlobalStageState L} (henv : EnvEq S st) (ht : 0 < S.t)
    {b c ν ρ δ v₀ : ℝ} {K : ℕ} (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < L) (hb : 0 ≤ b) (hc : 0 < c)
    (hc12 : c ≤ 12) (hν : 0 < ν) (hν1 : ν ≤ 1) (hνc : ν ≤ c / 48) (hνb : 2 * ν * b ≤ 1)
    (hmet : ∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L S.terminalSet x z)
    (hδ : 0 < δ) (hK : 6 / c ≤ (K : ℝ) * δ) (hv₀ : 0 ≤ v₀)
    (B : Finset (Torus3D L)) (r₀ r : Torus3D L → ℂ)
    (hr₀ : ∀ i ∈ S.activeSet, c ≤ S.t * (r₀ i).im) {x : Torus3D L} (hx : x ∈ S.activeSet)
    (hs : Replay.sameCell (boxCuts kf (trimBox B st) st.activeSet (withR st r₀).physDiag K δ) S.E st.E)
    (hE : S.E ∉ boxCuts kf (trimBox B st) st.activeSet (withR st r₀).physDiag K δ)
    (he : st.E ∉ boxCuts kf (trimBox B st) st.activeSet (withR st r₀).physDiag K δ)
    (hρ : 2 * b + 1 < ρ) (hB : ∀ v, dR x v < ρ → v ∈ B)
    (hr : ∀ i ∈ S.activeSet, c ≤ S.t * (r i).im) (hrv : ∀ i ∈ S.activeSet, ‖r i - r₀ i‖ ≤ v₀) :
    ‖boxRes B st.t (withR st r) (fun _ => 1) x x - (withR S r).fullRes x x‖ ≤
      ((1 + 6 / c * (S.t * v₀)) * (trimBox B S).card) ^ 2 * (Real.sqrt 2 * (trimBox B S).card * δ) +
        cutErr (6 / c) ν 0 (ρ - (2 * b + 2)) := by
  classical
  have hdA : ∀ (q : Torus3D L → ℂ) (i), i ∈ S.activeSet →
      (withR S q).physDiag i = ((S.site i).a : ℂ) - (S.t : ℂ) * q i := fun q i hi =>
    physDiag_active (st := withR S q) hi
  have hdT : ∀ (q : Torus3D L → ℂ) (i), i ∉ S.activeSet → (withR S q).physDiag i = ((S.site i).a : ℂ) :=
    fun q i hi => physDiag_terminal (st := withR S q) hi
  have him : ∀ (q : Torus3D L → ℂ) (i), i ∈ S.activeSet →
      -((withR S q).physDiag i).im = S.t * (q i).im := fun q i hi => by
    rw [hdA q i hi]; simp
  have hreal : ∀ q : Torus3D L → ℂ, ∀ i ∈ trimBox B S, i ∉ S.activeSet → ((withR S q).physDiag i).im = 0 :=
    fun q i _ hi => by rw [hdT q i hi]; exact Complex.ofReal_im _
  have hdamp : ∀ i ∈ trimBox B S, i ∈ S.activeSet → c ≤ -((withR S r).physDiag i).im :=
    fun i _ hi => by rw [him r i hi]; exact hr i hi
  have hdamp₀ : ∀ i ∈ trimBox B S, i ∈ S.activeSet → c ≤ -((withR S r₀).physDiag i).im :=
    fun i _ hi => by rw [him r₀ i hi]; exact hr₀ i hi
  have hg : 0 < 6 / c := by positivity
  have hle1 : ∀ i j : Torus3D L, 6 / c * Real.exp (-(ν * dR i j)) ≤ 6 / c := fun i j =>
    mul_le_of_le_one_right hg.le (Real.exp_le_one_iff.2 (by
      have := mul_nonneg hν.le (dR_nonneg i j); linarith))
  have hBy := fun p : ℝ =>
    box_ext_decay S B (withR S r).physDiag p hL hc hc12 hν.le hνc hνb hmet (hreal r) hdamp
  have hB0 := fun p : ℝ =>
    box_ext_decay S B (withR S r₀).physDiag p hL hc hc12 hν.le hνc hνb hmet (hreal r₀) hdamp₀
  rw [henv.trim, henv.active, henv.diag] at hs hE he
  have hvar := box_energy_var (trimBox B S) S.activeSet (withR S r₀).physDiag (withR S r).physDiag
    (g := 6 / c) (v := S.t * v₀) hδ hg.le (by positivity) hK
    (fun p => (hB0 p).1) (fun p => (hBy p).1)
    (fun p i hi j hj => ((hB0 p).2 i hi j hj).trans (hle1 i j))
    (fun p i hi j hj => ((hBy p).2 i hi j hj).trans (hle1 i j))
    (fun i _ hi => by rw [hdT r i hi, hdT r₀ i hi])
    (fun i _ hi => by
      rw [hdA r i hi, hdA r₀ i hi,
        show ((S.site i).a : ℂ) - (S.t : ℂ) * r i - (((S.site i).a : ℂ) - (S.t : ℂ) * r₀ i) =
          -((S.t : ℂ) * (r i - r₀ i)) by ring, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left (hrv i hi) ht.le)
    hs hE he hx hx
  obtain ⟨hMG, -, hdecG⟩ := stage_decay (withR S r) hL hc hc12 hν.le hνc hνb
    (fun i hi => hr i hi) subset_rfl hmet
  rw [fullOp_eq_latOp hL3] at hMG
  have hcmp := box_compare S B (withR S r).physDiag (withR S r).physDiag S.E hL hb hc hc12 hν hν1 hνc
    hνb le_rfl hMG hdecG hmet (hreal r) hdamp (fun _ _ _ => rfl) (fun i _ _ => by simp) hx hρ hB hx
  have hexp : Real.exp (-(ν / 4 * dR x x)) = 1 := by
    have : dR x x = 0 := by unfold dR; rw [torusL1Dist_self]; simp
    rw [this]; simp
  rw [hexp, mul_one] at hcmp
  rw [boxRes_withR hL3, henv.trim, henv.diag]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (cutExt (trimBox B S) (withR S r).physDiag S.E x x) _).trans (add_le_add ?_ hcmp)
  rw [norm_sub_rev]; exact hvar

/-- **One box half-step against the exact one**, from the difference `D` of the diagonal entries. -/
theorem box_step_close (hL3 : 3 ≤ L) {S st : GlobalStageState L} (henv : EnvEq S st)
    (ht : 0 < S.t) (hℓ : ∀ i ∈ S.activeSet, 0 < (S.site i).ℓ) (hTT : IsUnit (termBlockReal S).det)
    {M_1 D : ℝ} (hM1 : 0 ≤ M_1) (B : Torus3D L → Finset (Torus3D L)) (r₀ : Torus3D L → ℂ)
    {x : Torus3D L} (hx : x ∈ S.activeSet) (w : {i // i ∈ S.activeSet} → ℂ) (hw : ∀ i, 0 < (w i).im)
    (hA : ‖Replay.A_coupled (S.site x).a S.t (w ⟨x, hx⟩)‖ ≤ M_1) (hAℓ : (S.site x).kind ≠ .coupled → (S.site x).ℓ ≤ M_1)
    (hdiff : ‖boxRes (B x) st.t (withR st (extR S w r₀)) (fun _ => 1) x x -
      (withR S (extR S w r₀)).fullRes x x‖ ≤ D) :
    ‖resetBoxMap B st (extR S w r₀) x - (stageResetParams S ht hℓ hTT).halfStepPhi w ⟨x, hx⟩‖ ≤
      M_1 ^ 2 * D := by
  rw [matG_eq_withR hL3 ht hℓ hTT r₀ w hw ⟨x, hx⟩ ⟨x, hx⟩] at hdiff
  have hrx : extR S w r₀ x = w ⟨x, hx⟩ := dite_eq_left hx
  rw [resetBoxMap_eq, hrx, henv.kind x, henv.a x, henv.l x]
  generalize boxRes (B x) st.t (withR st (extR S w r₀)) (fun _ => 1) x x = Gb at hdiff ⊢
  have hfin : ∀ a : ℂ, ‖a‖ ≤ M_1 →
      ‖(1 / 2 : ℂ) * a * a * (Gb - (stageResetParams S ht hℓ hTT).matG w ⟨x, hx⟩ ⟨x, hx⟩)‖ ≤
        M_1 ^ 2 * D := fun a ha => by
    rw [norm_mul]
    refine mul_le_mul ?_ hdiff (norm_nonneg _) (by positivity)
    rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    nlinarith [norm_nonneg a, mul_le_mul ha ha (norm_nonneg a) hM1]
  have hkne : (S.site x).kind ≠ .terminal := mem_active_iff.1 hx
  cases hk : (S.site x).kind with
  | terminal => exact absurd hk hkne
  | coupled =>
    have e2 : (stageResetParams S ht hℓ hTT).halfStepPhi w ⟨x, hx⟩ = w ⟨x, hx⟩ + (1 / 2 : ℂ) *
        Replay.A_coupled (S.site x).a S.t (w ⟨x, hx⟩) * Replay.U_coupled (S.site x).a S.t (w ⟨x, hx⟩)
          ((stageResetParams S ht hℓ hTT).matG w ⟨x, hx⟩ ⟨x, hx⟩) := by
      have hc' : (stageResetParams S ht hℓ hTT).isCoupled ⟨x, hx⟩ = true := decide_eq_true hk
      simp only [ResetParams.halfStepPhi, ResetParams.siteA, ResetParams.siteU, hc', ↓reduceIte]
      rfl
    rw [e2, henv.t]
    refine le_of_eq_of_le (congrArg norm ?_) (hfin _ hA)
    unfold Replay.U_coupled; ring
  | auxiliary =>
    have e2 : (stageResetParams S ht hℓ hTT).halfStepPhi w ⟨x, hx⟩ = w ⟨x, hx⟩ + (1 / 2 : ℂ) *
        ((S.site x).ℓ : ℂ) * Replay.U_aux (S.site x).ℓ (w ⟨x, hx⟩)
          ((stageResetParams S ht hℓ hTT).matG w ⟨x, hx⟩ ⟨x, hx⟩) := by
      have hc' : (stageResetParams S ht hℓ hTT).isCoupled ⟨x, hx⟩ = false :=
        decide_eq_false (by rw [hk]; exact SiteKind.noConfusion)
      simp only [ResetParams.halfStepPhi, ResetParams.siteA, ResetParams.siteU, hc', Bool.false_eq_true,
        ↓reduceIte]
      rfl
    rw [e2]
    refine le_of_eq_of_le (congrArg norm ?_) (hfin ((S.site x).ℓ : ℂ) ?_)
    · unfold Replay.U_aux; ring
    · rw [Complex.norm_real, Real.norm_of_nonneg (hℓ x hx).le]; exact hAℓ (by rw [hk]; exact SiteKind.noConfusion)

end

end Anderson3D.GapLoc
