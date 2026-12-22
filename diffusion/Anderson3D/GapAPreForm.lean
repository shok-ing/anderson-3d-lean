import Anderson3D.GapAPreTrace

/-!
# Part A, prefix legality: broad comparison at a prefix

`portD T st f` is the comparison form of the ports of a tile. One step raises it by at most the form
of the raw record (`form_step`), since the trace over the removed ports is a minimum. Along a run
(`FormTel`) the raw record is a graph Laplacian and `portD st ≤ portD entry + ⟨f, rawL f⟩`. With the
stop cap of `recL` and a broad bound at entry this gives `hBroad_local` (`broad_local`), and at a
good state `BroadN` (`broadN_of_good`).
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.GapA.Exec Anderson3D.GapAL
open AndersonTools

open private bfsCascade_root_and_unmarked from Anderson3D.TileMatrixMoments

noncomputable section

/-! ### One elimination step for weights on a finite set -/

section Lap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Graph form. -/
def gForm (w : ι → ι → ℝ) (f : ι → ℂ) : ℝ := (1 / 2 : ℝ) * ∑ a, ∑ b, w a b * ‖f a - f b‖ ^ 2

omit [DecidableEq ι] in
lemma gForm_add (w w' : ι → ι → ℝ) (f : ι → ℂ) :
    gForm (fun a b => w a b + w' a b) f = gForm w f + gForm w' f := by
  unfold gForm
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

omit [DecidableEq ι] in
lemma gForm_zero (f : ι → ℂ) : gForm (fun _ _ => 0) f = 0 := by unfold gForm; simp

/-- Record of an elimination step on the surviving ports `S`. -/
def recW2 (S : ι → Prop) [DecidablePred S] (V : Finset ι) (w0 w1 : ι → ι → ℝ) (a b : ι) : ℝ :=
  if S a ∧ S b then
    w1 a b - w0 a b - ∑ u : {v // v ∈ V}, ∑ v : {v // v ∈ V}, w0 a u.1 *
      (Matrix.of fun u v : {v // v ∈ V} => TrialUpdates.graphLaplacian w0 u.1 v.1)⁻¹ u v * w0 v.1 b
  else 0

variable {S : ι → Prop} [DecidablePred S] {V : Finset ι} {w0 w1 : ι → ι → ℝ}

/-- The block of the Laplacian is `elimD` of the weights. -/
lemma block_eq (h0 : ∀ a b, w0 b a = w0 a b) (hSV : ∀ a, S a → a ∉ V)
    (hsupp : ∀ a b, w0 a b ≠ 0 → S b ∨ b ∈ V) :
    (Matrix.of fun u v : {v // v ∈ V} => TrialUpdates.graphLaplacian w0 u.1 v.1) =
      elimD (fun u v : {v // v ∈ V} => w0 u.1 v.1)
        (fun (u : {v // v ∈ V}) b => if S b then w0 u.1 b else 0) := by
  have _ := h0
  ext u v
  change TrialUpdates.graphLaplacian w0 u.1 v.1 = _
  unfold TrialUpdates.graphLaplacian elimD
  by_cases h : u = v
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have h1 : ∀ b, (if b = u.1 then 0 else w0 u.1 b) =
        (if b ∈ V then (if b = u.1 then 0 else w0 u.1 b) else 0) + (if S b then w0 u.1 b else 0) := by
      intro b
      by_cases hV : b ∈ V
      · have hS : ¬ S b := fun hS => hSV b hS hV
        rw [ite_eq_left hV, ite_eq_right hS, add_zero]
      · have hne : b ≠ u.1 := fun hb => hV (hb ▸ u.2)
        rw [ite_eq_right hV, ite_eq_right hne, zero_add]
        by_cases hS : S b
        · rw [ite_eq_left hS]
        · rw [ite_eq_right hS]
          by_contra h2
          rcases hsupp _ _ h2 with h3 | h3
          · exact hS h3
          · exact hV h3
    rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, ← Finset.sum_coe_sort V (fun b => if b = u.1 then 0 else w0 u.1 b)]
    refine congrArg₂ _ (Finset.sum_congr rfl fun b _ => ?_) rfl
    by_cases hb : b = u
    · rw [ite_eq_left hb, ite_eq_left (congrArg Subtype.val hb)]
    · rw [ite_eq_right hb, ite_eq_right fun h' => hb (Subtype.ext h')]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (Subtype.ext h')]

lemma recW2_eq (h0 : ∀ a b, w0 b a = w0 a b) (hSV : ∀ a, S a → a ∉ V)
    (hsupp : ∀ a b, w0 a b ≠ 0 → S b ∨ b ∈ V) (a b : ι) :
    recW2 S V w0 w1 a b = (if S a ∧ S b then w1 a b else 0) - (if S a ∧ S b then w0 a b else 0) -
      schurW (fun u v : {v // v ∈ V} => w0 u.1 v.1)
        (fun (u : {v // v ∈ V}) b => if S b then w0 u.1 b else 0) a b := by
  unfold recW2 schurW
  rw [block_eq h0 hSV hsupp]
  by_cases h : S a ∧ S b
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    refine congrArg _ (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_)
    beta_reduce
    rw [ite_eq_left h.1, ite_eq_left h.2, h0 u.1 a]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, sub_zero, zero_sub, eq_comm, neg_eq_zero]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    beta_reduce
    by_cases ha : S a
    · rw [ite_eq_right fun hb => h ⟨ha, hb⟩, mul_zero]
    · rw [ite_eq_right ha, zero_mul, zero_mul]

omit [DecidableEq ι] in
lemma schurW_symm {α : Type*} [Fintype α] [DecidableEq α] {W : α → α → ℝ}
    (hW : ∀ u v, W v u = W u v) (B : α → ι → ℝ) (a b : ι) : schurW W B b a = schurW W B a b := by
  have hisym : ((elimD W B)⁻¹)ᵀ = (elimD W B)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, elimD_symm hW B]
  unfold schurW
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [show (elimD W B)⁻¹ v u = (elimD W B)⁻¹ u v from congrFun (congrFun hisym u) v]; ring

lemma recW2_symm (h0 : ∀ a b, w0 b a = w0 a b) (h1 : ∀ a b, w1 b a = w1 a b)
    (hSV : ∀ a, S a → a ∉ V) (hsupp : ∀ a b, w0 a b ≠ 0 → S b ∨ b ∈ V) (a b : ι) :
    recW2 S V w0 w1 b a = recW2 S V w0 w1 a b := by
  rw [recW2_eq h0 hSV hsupp, recW2_eq h0 hSV hsupp, schurW_symm (fun u v => h0 u.1 v.1), h1, h0]
  rw [show (if S b ∧ S a then w1 a b else 0) = if S a ∧ S b then w1 a b else 0 by simp only [and_comm],
    show (if S b ∧ S a then w0 a b else 0) = if S a ∧ S b then w0 a b else 0 by simp only [and_comm]]

lemma sum_sub_ite (V : Finset ι) (g : ι → ℝ) :
    ∑ u : {v // v ∈ V}, g u.1 = ∑ a, if a ∈ V then g a else 0 := by
  rw [Finset.sum_coe_sort V g, Finset.sum_ite_mem, Finset.univ_inter]

/-- **One elimination step**: the new form is at most the old form plus the form of the record. -/
theorem gForm_step (h0 : ∀ a b, w0 b a = w0 a b) (hnn : ∀ a b, 0 ≤ w0 a b)
    (hSV : ∀ a, S a → a ∉ V) (hsupp : ∀ a b, w0 a b ≠ 0 → S b ∨ b ∈ V)
    (hsupp1 : ∀ a b, w1 a b ≠ 0 → S a ∧ S b) (f : ι → ℂ) :
    gForm w1 f ≤ gForm w0 f + gForm (recW2 S V w0 w1) f := by
  set W : {v // v ∈ V} → {v // v ∈ V} → ℝ := fun u v => w0 u.1 v.1 with hW
  set B : {v // v ∈ V} → ι → ℝ := fun u b => if S b then w0 u.1 b else 0 with hB
  have hs := schur_le (W := W) (B := B) (fun u v => h0 u.1 v.1) (fun u v => hnn _ _)
    (fun u a => by rw [hB]; dsimp only; split_ifs; exacts [hnn _ _, le_rfl]) (fun u => f u.1) f
  have h1 : gForm (recW2 S V w0 w1) f = gForm w1 f -
      gForm (fun a b => if S a ∧ S b then w0 a b else 0) f - gForm (schurW W B) f := by
    unfold gForm
    rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h2 : (if S a ∧ S b then w1 a b else 0) = w1 a b := by
      by_cases h : S a ∧ S b
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]; by_contra h3; exact h (hsupp1 a b (Ne.symm h3))
    rw [recW2_eq h0 hSV hsupp, h2]; ring
  -- the four blocks inside the original form
  set d : ι → ι → ℝ := fun a b => w0 a b * ‖f a - f b‖ ^ 2 with hd
  have hdnn : ∀ a b, 0 ≤ d a b := fun a b => mul_nonneg (hnn a b) (sq_nonneg _)
  have hdsym : ∀ a b, d b a = d a b := fun a b => by rw [hd]; dsimp only; rw [h0, norm_sub_rev]
  have hVV : ∑ u, ∑ v, W u v * ‖f u.1 - f v.1‖ ^ 2 =
      ∑ a, ∑ b, if a ∈ V ∧ b ∈ V then d a b else 0 := by
    refine (sum_sub_ite V fun a => ∑ v : {v // v ∈ V}, d a v.1).trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ V
    · rw [ite_eq_left ha, sum_sub_ite V (d a)]
      exact Finset.sum_congr rfl fun b _ => by simp only [ha, true_and]
    · rw [ite_eq_right ha, eq_comm]
      exact Finset.sum_eq_zero fun b _ => ite_eq_right fun h => ha h.1
  have hVS : ∑ u, ∑ a, B u a * ‖f u.1 - f a‖ ^ 2 = ∑ a, ∑ b, if a ∈ V ∧ S b then d a b else 0 := by
    refine (sum_sub_ite V fun u => ∑ a, (if S a then w0 u a else 0) * ‖f u - f a‖ ^ 2).trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ V
    · rw [ite_eq_left ha]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : S b
      · rw [ite_eq_left hb, ite_eq_left ⟨ha, hb⟩]
      · rw [ite_eq_right hb, ite_eq_right fun h => hb h.2, zero_mul]
    · rw [ite_eq_right ha, eq_comm]
      exact Finset.sum_eq_zero fun b _ => ite_eq_right fun h => ha h.1
  have hSVs : ∑ a, ∑ b, (if a ∈ V ∧ S b then d a b else 0) =
      ∑ a, ∑ b, if S a ∧ b ∈ V then d a b else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hdsym]; simp only [and_comm]
  have hSS : ∑ a, ∑ b, (if S a ∧ S b then w0 a b else 0) * ‖f a - f b‖ ^ 2 =
      ∑ a, ∑ b, if S a ∧ S b then d a b else 0 :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      split_ifs <;> simp [hd]
  have hall : ∑ a, ∑ b, (if S a ∧ S b then d a b else 0) + ∑ a, ∑ b, (if a ∈ V ∧ b ∈ V then d a b else 0) +
      ∑ a, ∑ b, (if a ∈ V ∧ S b then d a b else 0) + ∑ a, ∑ b, (if S a ∧ b ∈ V then d a b else 0) ≤
      ∑ a, ∑ b, d a b := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have hn := hdnn a b
    by_cases h1 : S a <;> by_cases h2 : S b <;> by_cases h3 : a ∈ V <;> by_cases h4 : b ∈ V <;>
      first
        | exact absurd h3 (hSV a h1)
        | exact absurd h4 (hSV b h2)
        | simp [h1, h2, h3, h4, hn]
  have hfin : gForm (fun a b => if S a ∧ S b then w0 a b else 0) f + gForm (schurW W B) f ≤ gForm w0 f := by
    have hs' : gForm (schurW W B) f ≤ (1 / 2 : ℝ) * ∑ u, ∑ v, W u v * ‖f u.1 - f v.1‖ ^ 2 +
      ∑ u, ∑ a, B u a * ‖f u.1 - f a‖ ^ 2 := hs
    rw [hVV, hVS] at hs'
    have e1 : gForm (fun a b => if S a ∧ S b then w0 a b else 0) f =
        (1 / 2 : ℝ) * ∑ a, ∑ b, if S a ∧ S b then d a b else 0 := by unfold gForm; rw [hSS]
    have e2 : gForm w0 f = (1 / 2 : ℝ) * ∑ a, ∑ b, d a b := rfl
    rw [← hSVs] at hall
    rw [e1, e2]; linarith
  linarith

end Lap

/-! ### The comparison form of a tile state -/

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- Weights of the comparison form. -/
def portW (T : TileConfig P H s l) (st : TileExecState P H T) (a b : PortIdx T) : ℝ :=
  tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b

/-- Comparison form of the ports of the tile. -/
def portD (T : TileConfig P H s l) (st : TileExecState P H T) (f : PortIdx T → ℂ) : ℝ :=
  gForm (portW T st) f

lemma portD_eq (st : TileExecState P H T) (f : PortIdx T → ℂ) :
    portD T st f = TrialUpdates.portDirichlet (tilePortP T st) (TrialUpdates.entryF (tilePortT T st)) f :=
  rfl

lemma portW_zero {st : TileExecState P H T} {a b : PortIdx T}
    (h : tilePortMass2 T st a = 0 ∨ tilePortMass2 T st b = 0) : portW T st a b = 0 := by
  unfold portW TrialUpdates.entryF
  rw [tilePortT_eq_zero_of_mass_zero h]; simp

lemma portW_symm {st : TileExecState P H T} (hG : st.fullGᵀ = st.fullG) (a b : PortIdx T) :
    portW T st b a = portW T st a b := by
  unfold portW TrialUpdates.entryF
  rw [show tilePortT T st b a = tilePortT T st a b from
    congrFun (congrFun (tilePortT_transpose hG) a) b]
  ring

lemma portP_nonneg {st : TileExecState P H T}
    (hr : ∀ i ∈ st.curSt.activeSet, 0 ≤ (st.curSt.site i).rExact.im) (a : PortIdx T) :
    0 ≤ tilePortP T st a := by
  by_cases h : portSite T a ∈ st.curSt.activeSet
  · unfold tilePortP TrialUpdates.portP TrialUpdates.pSite
    exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (hr _ h) (norm_nonneg _))
  · rw [tilePortP_eq_zero_of_mass_zero (by simp [tilePortMass2, h])]

lemma portW_nonneg {st : TileExecState P H T}
    (hr : ∀ i ∈ st.curSt.activeSet, 0 ≤ (st.curSt.site i).rExact.im) (a b : PortIdx T) :
    0 ≤ portW T st a b :=
  mul_nonneg (mul_nonneg (portP_nonneg hr a) (portP_nonneg hr b)) (sq_nonneg _)

lemma portD_nonneg {st : TileExecState P H T}
    (hr : ∀ i ∈ st.curSt.activeSet, 0 ≤ (st.curSt.site i).rExact.im) (f : PortIdx T → ℂ) :
    0 ≤ portD T st f :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (portW_nonneg hr a b) (sq_nonneg _))

/-- **Telescoped comparison form**: the raw record is a graph Laplacian and bounds the growth of the
form since the state `b`. -/
def FormTel (b st : TileExecState P H T) : Prop :=
  ∃ w : PortIdx T → PortIdx T → ℝ, (∀ a c, w c a = w a c) ∧ rawL T st = lapC w ∧
    ∀ f, portD T st f ≤ portD T b f + gForm w f

lemma lapC_add' {D : ℕ} (w w' : Fin D → Fin D → ℝ) :
    lapC (fun a b => w a b + w' a b) = lapC w + lapC w' := by
  ext a b
  change ((TrialUpdates.graphLaplacian _ a b : ℝ) : ℂ) =
    ((TrialUpdates.graphLaplacian w a b : ℝ) : ℂ) + ((TrialUpdates.graphLaplacian w' a b : ℝ) : ℂ)
  rw [← Complex.ofReal_add]
  congr 1
  unfold TrialUpdates.graphLaplacian
  by_cases h : a = b
  · simp only [h, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  · simp only [h, ↓reduceIte]; ring

/-- The record of a step in the raw basis. -/
lemma rawL_advance {A_pass : ℝ} (st preN : TileExecState P H T) (V : Finset (PortIdx T))
    (far : Torus3D H.L → Torus3D H.L → Bool) :
    rawL T (advanceTileRecords T A_pass st preN V far) = rawL T st +
      lapC (recW2 (fun a => 0 < tilePortMass2 T preN a ∧ a ∉ V) V (portW T st) (portW T preN)) := by
  have h1 := rawL_rieszLMat T
    (recW2 (fun a => 0 < tilePortMass2 T preN a ∧ a ∉ V) V (portW T st) (portW T preN))
  dsimp only at h1
  have h2 : (advanceTileRecords T A_pass st preN V far).recL = st.recL + rieszLMat T
      (recW2 (fun a => 0 < tilePortMass2 T preN a ∧ a ∉ V) V (portW T st) (portW T preN)) := by
    change st.recL + localLIncrement T st preN V = _
    refine congrArg _ ?_
    unfold localLIncrement rieszLMat
    dsimp only
    refine congrArg (fun w => _ * (Matrix.of fun a b => ((TrialUpdates.graphLaplacian w a b : ℝ) : ℂ)) * _) ?_
    funext a b
    unfold recW2
    by_cases h : 0 < tilePortMass2 T preN a ∧ 0 < tilePortMass2 T preN b ∧ a ∉ V ∧ b ∉ V
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left ⟨⟨h.1, h.2.2.1⟩, h.2.1, h.2.2.2⟩]; rfl
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1.1, h'.2.1, h'.1.2, h'.2.2⟩]
  unfold rawL
  dsimp only
  rw [h2, Matrix.mul_add, Matrix.add_mul, h1]

/-- One numerical step, from the way the ports are removed. -/
lemma formTel_advance {A_pass : ℝ} {b st preN : TileExecState P H T} {V : Finset (PortIdx T)}
    {far : Torus3D H.L → Torus3D H.L → Bool} (h : FormTel b st)
    (hG : st.fullGᵀ = st.fullG) (hG' : preN.fullGᵀ = preN.fullG)
    (hr : ∀ i ∈ st.curSt.activeSet, 0 ≤ (st.curSt.site i).rExact.im)
    (hm : ∀ a, 0 ≤ tilePortMass2 T preN a) (hV : ∀ a ∈ V, tilePortMass2 T preN a = 0)
    (hkeep : ∀ a, a ∉ V → tilePortMass2 T st a ≠ 0 → tilePortMass2 T preN a ≠ 0) :
    FormTel b (advanceTileRecords T A_pass st preN V far) := by
  obtain ⟨w, hw, hraw, hform⟩ := h
  have hsupp : ∀ a c, portW T st a c ≠ 0 → (0 < tilePortMass2 T preN c ∧ c ∉ V) ∨ c ∈ V := by
    intro a c hac
    by_cases hc : c ∈ V
    · exact Or.inr hc
    · have h1 : tilePortMass2 T st c ≠ 0 := fun h0 => hac (portW_zero (Or.inr h0))
      exact Or.inl ⟨lt_of_le_of_ne (hm c) (Ne.symm (hkeep c hc h1)), hc⟩
  have hsupp1 : ∀ a c, portW T preN a c ≠ 0 →
      (0 < tilePortMass2 T preN a ∧ a ∉ V) ∧ (0 < tilePortMass2 T preN c ∧ c ∉ V) := by
    intro a c hac
    have h1 : tilePortMass2 T preN a ≠ 0 := fun h0 => hac (portW_zero (Or.inl h0))
    have h2 : tilePortMass2 T preN c ≠ 0 := fun h0 => hac (portW_zero (Or.inr h0))
    exact ⟨⟨lt_of_le_of_ne (hm a) (Ne.symm h1), fun h' => h1 (hV a h')⟩,
      ⟨lt_of_le_of_ne (hm c) (Ne.symm h2), fun h' => h2 (hV c h')⟩⟩
  refine ⟨fun a c => w a c +
    recW2 (fun a => 0 < tilePortMass2 T preN a ∧ a ∉ V) V (portW T st) (portW T preN) a c, ?_, ?_, ?_⟩
  · intro a c
    beta_reduce
    rw [hw, recW2_symm (portW_symm hG) (portW_symm hG') (fun a ha => ha.2) hsupp]
  · rw [rawL_advance, hraw, lapC_add']
  · intro f
    rw [gForm_add]
    have h1 := gForm_step (S := fun a => 0 < tilePortMass2 T preN a ∧ a ∉ V) (V := V)
      (portW_symm hG) (portW_nonneg hr) (fun a ha => ha.2) hsupp hsupp1 f
    have h2 := hform f
    have h3 : portD T (advanceTileRecords T A_pass st preN V far) f = gForm (portW T preN) f := rfl
    have h4 : portD T st f = gForm (portW T st) f := rfl
    linarith

/-- Port masses depend only on the masses, the active set and the remaining slots at active sites. -/
lemma portMass2_congr {st st' : TileExecState P H T} {a : PortIdx T}
    (h1 : portSite T a ∈ st'.curSt.activeSet ↔ portSite T a ∈ st.curSt.activeSet)
    (h2 : portSite T a ∈ st.curSt.activeSet → (portSite T a ∈ st'.remSlots ↔ portSite T a ∈ st.remSlots))
    (h3 : st'.portMass (portSite T a) = st.portMass (portSite T a)) :
    tilePortMass2 T st' a = tilePortMass2 T st a := by
  unfold tilePortMass2
  by_cases h : portSite T a ∈ st.curSt.activeSet
  · simp only [h1, h2 h, h, h3]
  · simp only [h1, h, not_false_eq_true, ↓reduceIte]

/-- After a single slot the bit port of `x` has mass zero and all other masses stay nonzero. -/
lemma single_masses {st preN : TileExecState P H T} {x : Torus3D H.L} (hnd : st.remSlots.Nodup)
    (hrem : preN.remSlots = st.remSlots.erase x)
    (hact : ∀ i, i ∈ preN.curSt.activeSet ↔ i ∈ st.curSt.activeSet)
    (hpm : ∀ i, preN.portMass i = if i = x then P.q else st.portMass i) :
    (∀ a ∈ bitPorts T x, tilePortMass2 T preN a = 0) ∧
    ∀ a, a ∉ bitPorts T x → tilePortMass2 T st a ≠ 0 → tilePortMass2 T preN a ≠ 0 := by
  have hxn : x ∉ preN.remSlots := by rw [hrem]; exact fun h => (List.Nodup.mem_erase_iff hnd).mp h |>.1 rfl
  refine ⟨fun a ha => ?_, fun a ha h0 => ?_⟩
  · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp ha).2
    unfold tilePortMass2
    dsimp only
    rw [h1, ite_eq_right hxn, h2, ite_eq_left rfl]
    split_ifs <;> rfl
  · by_cases hax : portSite T a = x
    · have hb : portIsBit T a = false := by
        cases hb : portIsBit T a with
        | false => rfl
        | true => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax, hb⟩) ha
      have hac : x ∈ st.curSt.activeSet := by
        by_contra h; exact h0 (by unfold tilePortMass2; dsimp only; rw [hax, ite_eq_left h])
      unfold tilePortMass2
      dsimp only
      rw [hax, ite_eq_right (not_not.mpr ((hact x).2 hac)), ite_eq_right hxn, hb,
        ite_eq_right Bool.false_ne_true, hpm, ite_eq_left rfl]
      exact P.hq0.ne'
    · rwa [portMass2_congr (hact _) (fun _ => by rw [hrem, List.mem_erase_of_ne hax])
        (by rw [hpm, ite_eq_right hax])]

/-- **One unstopped step keeps the telescoped comparison form.** -/
theorem form_step {A_pass : ℝ} {b st st' : TileExecState P H T} (hsh : StepShape A_pass st st')
    (hnd : st.remSlots.Nodup) (hc : MatCore st) (hc' : MatCore st')
    (hr : ∀ i ∈ st.curSt.activeSet, 0 ≤ (st.curSt.site i).rExact.im) (h : FormTel b st) :
    FormTel b st' := by
  have hG := hc.symm
  have hmn := hc.mass_nn
  have hG' := hc'.symm
  have hm := fun a => tilePortMass2_nonneg T st' hc'.mass_nn a
  cases hsh with
  | skip i sl rc hsl hact h' =>
    obtain ⟨w, h1, h2, h3⟩ := h
    have hmm : tilePortMass2 T st' = tilePortMass2 T st := by
      subst h'
      funext a
      exact portMass2_congr Iff.rfl (fun ha => ⟨fun h => hsl.subset h, fun h => hact _ ha h⟩) rfl
    have hD : portW T st' = portW T st := by
      have hT : tilePortT T st' = tilePortT T st := by
        unfold tilePortT; rw [hmm]; subst h'; rfl
      have hP : tilePortP T st' = tilePortP T st := by
        funext a; unfold tilePortP; rw [hmm]; subst h'; rfl
      funext a c; unfold portW; rw [hT, hP]
    refine ⟨w, h1, ?_, fun f => ?_⟩
    · subst h'; exact h2
    · have h4 : portD T st' f = portD T st f := by unfold portD; rw [hD]
      rw [h4]; exact h3 f
  | aux x ξ rc hx hk ha h' =>
    subst h'
    obtain ⟨h1, h2⟩ := single_masses (preN := preAux st x ξ rc) hnd rfl
      (fun i => by
        rw [show (preAux st x ξ rc).curSt.activeSet = st.curSt.activeSet from
          Finset.ext fun i => by
            have := active_single st x (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).1 rfl i
            simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact not_congr (Eq.congr_left this)]) (fun i => rfl)
    exact formTel_advance h hG hG' hr hm h1 h2
  | cpl x f rc hx hk ha h' =>
    subst h'
    obtain ⟨h1, h2⟩ := single_masses (preN := preCpl st x f rc) hnd rfl
      (fun i => by
        rw [show (preCpl st x f rc).curSt.activeSet = st.curSt.activeSet from
          Finset.ext fun i => by
            have := active_single st x
              (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f).1 rfl i
            simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact not_congr (Eq.congr_left this)]) (fun i => rfl)
    exact formTel_advance h hG hG' hr hm h1 h2
  | casc x fin rc far hx hk ha hlate hab h' =>
    subst h'
    have hxZ : x ∈ (casc st x fin).queried :=
      (bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) _ st.savedSign fin x).2.2.1
        (bfsCascade_root_and_unmarked T.B_cap T.R0 _ st.savedSign fin x).1
    have hsite : ∀ i, (preCasc st x fin rc).curSt.site i =
        cascSite st (casc st x fin).queried fin i := fun i => rfl
    refine formTel_advance h hG hG' hr hm (fun a ha => ?_) (fun a ha h0 => ?_)
    · have hZ := (Finset.mem_filter.mp ha).2.1
      have hn : portSite T a ∉ (preCasc st x fin rc).curSt.activeSet := by
        intro h1
        have h2 := (Finset.mem_filter.mp h1).2
        rw [hsite] at h2
        unfold cascSite at h2
        rw [ite_eq_left hZ] at h2; exact h2 rfl
      unfold tilePortMass2
      dsimp only
      rw [ite_eq_left hn]
    · have hZ : portSite T a ∉ (casc st x fin).queried := fun hZ => ha
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ,
          lt_of_le_of_ne (tilePortMass2_nonneg T st hmn a) (Ne.symm h0)⟩)
      have hax : portSite T a ≠ x := fun h => hZ (h ▸ hxZ)
      rwa [portMass2_congr (st := st) (st' := preCasc st x fin rc) ?_
        (fun _ => List.mem_erase_of_ne hax) (ite_eq_right hZ)]
      simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsite]; unfold cascSite; rw [ite_eq_right hZ]

end

end Anderson3D.OrdinaryTile.GapAPre
