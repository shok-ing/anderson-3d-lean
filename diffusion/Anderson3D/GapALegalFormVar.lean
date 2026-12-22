import Anderson3D.GapALegalFormMerge
import Anderson3D.GapALegalFormPull
import Anderson3D.GapAPassRun

/-!
# Part A, O1: one deletion step on the box, and the variance term

* `fib_step`: abstract step. The new pulled back form minus the reduced old one is the form of `recW2`
  at the averages plus the variances times the changes of the row sums.
* `box_step`: the same for a deletion step of a tile, with `stepW` and `stepVar`.
* `stepVar_sum_le`: the variance terms of a trial telescope; ports that disappear stop contributing.
* `rec_form_leK`: `rec_form_le` for `runTilePrefixK` at a good prefix.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec
open AndersonTools TrialUpdates

noncomputable section

section Abstract

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']

/-- The weights `recW2` are the new weights minus the weights of the trace. -/
lemma recW2_eq_sub {S : Ω' → Prop} [DecidablePred S] {V : Finset Ω'} {W0 W1 : Ω' → Ω' → ℝ}
    (hSV : ∀ a, S a → a ∉ V) (h0 : ∀ a ∉ V, ¬ S a → ∀ b, W0 a b = 0 ∧ W0 b a = 0)
    (h1 : ∀ a, ¬ S a → ∀ b, W1 a b = 0 ∧ W1 b a = 0) (a b : Ω') :
    GapAPre.recW2 S V W0 W1 a b = W1 a b - redW V W0 a b := by
  unfold GapAPre.recW2 redW tileSchur
  by_cases hab : S a ∧ S b
  · rw [ite_eq_left hab, ite_eq_left ⟨hSV a hab.1, hSV b hab.2⟩]; ring
  rw [ite_eq_right hab]
  by_cases hV : a ∉ V ∧ b ∉ V
  · rw [ite_eq_left hV]
    rcases not_and_or.1 hab with h | h
    · rw [(h1 a h b).1, (h0 a hV.1 h b).1, Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
        rw [(h0 a hV.1 h u.1).1, zero_mul, zero_mul]]
      ring
    · rw [(h1 b h a).2, (h0 b hV.2 h a).2, Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
        rw [(h0 b hV.2 h v.1).2, mul_zero]]
      ring
  · rw [ite_eq_right hV]
    rcases not_and_or.1 hV with h | h
    · rw [(h1 a (fun hs => h (hSV a hs)) b).1, sub_zero]
    · rw [(h1 b (fun hs => h (hSV b hs)) a).2, sub_zero]

/-- **Averaging over the fibres in one deletion step.** -/
theorem fib_step {l : Ω → Ω'} {γ : Ω → ℝ} {S : Ω' → Prop} [DecidablePred S] {V : Finset Ω'}
    {W0 W1 : Ω' → Ω' → ℝ} (hSV : ∀ a, S a → a ∉ V)
    (h0 : ∀ a ∉ V, ¬ S a → ∀ b, W0 a b = 0 ∧ W0 b a = 0)
    (h1 : ∀ a, ¬ S a → ∀ b, W1 a b = 0 ∧ W1 b a = 0) (hs1 : ∀ a b, W1 b a = W1 a b)
    (hsr : ∀ a b, redW V W0 b a = redW V W0 a b) (hf0 : FibOK l γ W0) (hf1 : FibOK l γ W1) (f : Ω → ℂ) :
    dirE (pullW l γ W1) f - dirE (pullW l γ (redW V W0)) f =
      GapAPre.gForm (GapAPre.recW2 S V W0 W1) (fibAvg l γ f) +
        ∑ a, fibVar l γ f a * (∑ b, W1 a b - ∑ b, redW V W0 a b) := by
  have hfr : FibOK l γ (redW V W0) := fun a => (hf0 a).imp_right fun h => by
    refine ⟨fun b => ?_, fun b => ?_⟩
    · unfold redW tileSchur
      rw [h.1 b, Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
        rw [h.1 u.1, zero_mul, zero_mul], add_zero, ite_self]
    · unfold redW tileSchur
      rw [h.2 b, Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
        rw [h.2 v.1, mul_zero], add_zero, ite_self]
  have h2 : GapAPre.gForm (GapAPre.recW2 S V W0 W1) (fibAvg l γ f) =
      dirE W1 (fibAvg l γ f) - dirE (redW V W0) (fibAvg l γ f) := by
    unfold GapAPre.gForm dirE
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [recW2_eq_sub hSV h0 h1]; ring
  rw [fib_dirE hs1 hf1, fib_dirE hsr hfr, h2]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Telescoping sum over the steps at which a port is still alive. -/
lemma alive_telescope {α : Type*} (al : ℕ → α → Prop) [∀ j a, Decidable (al j a)] (R : ℕ → α → ℝ)
    {k : ℕ} {ρ : ℝ} {a : α} (hρ : 0 ≤ ρ) (hmono : ∀ j < k, al (j + 1) a → al j a)
    (hR : ∀ j ≤ k, al j a → |R j a - R 0 a| ≤ ρ) :
    |∑ j ∈ Finset.range k, (if al (j + 1) a then R (j + 1) a - R j a else 0)| ≤ ρ := by
  have key : ∀ m ≤ k, (al m a → ∑ j ∈ Finset.range m, (if al (j + 1) a then R (j + 1) a - R j a else 0) =
      R m a - R 0 a) ∧
      |∑ j ∈ Finset.range m, (if al (j + 1) a then R (j + 1) a - R j a else 0)| ≤ ρ := by
    intro m
    induction m with
    | zero => intro _; simpa using hρ
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hm)
      rw [Finset.sum_range_succ]
      by_cases h : al (m + 1) a
      · have h3 : ∑ j ∈ Finset.range m, (if al (j + 1) a then R (j + 1) a - R j a else 0) +
            (if al (m + 1) a then R (m + 1) a - R m a else 0) = R (m + 1) a - R 0 a := by
          rw [h1 (hmono m hm h), ite_eq_left h]; ring
        exact ⟨fun _ => h3, h3 ▸ hR (m + 1) hm h⟩
      · rw [ite_eq_right h, add_zero]
        exact ⟨fun h' => absurd h' h, h2⟩
  exact (key k le_rfl).2

end Abstract

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {A₀ : Finset (Torus3D H.L)}

/-! ### One deletion step of a tile -/

/-- **M1 for a deletion step.** Second term on the left: the `T` of `trace_local_global`. -/
theorem box_step (hL : 3 ≤ H.L) {e : Torus3D H.L → ℝ} {a0 : PortIdx T} {st pre : TileExecState P H T}
    {V : Finset (PortIdx T)} {Z : Finset (Torus3D H.L)} (hZ : StepData st pre V Z) (hO' : ExecOK T pre)
    (hI' : SlotInv T e pre) (hB : BoxPull A₀ T e a0 st)
    (hB' : BoxPull A₀ T e a0 pre) (hE : ElimAt V (GapAPre.portW T st)) (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ)
    (v : Torus3D H.L → ℂ) :
    dirE (locW (boxQ A₀ T) (portWt (P := P) A₀ (ofExec T pre))) f -
        dirE (pullW (boxL T a0) (boxG T e) (redW V (GapAPre.portW T st))) f =
      GapAPre.gForm (stepW T st pre V) (boxF T e a0 f v) + stepVar T e a0 st pre f := by
  classical
  have hz : ∀ {st : TileExecState P H T}, SlotInv T e st → ∀ a, ¬ 0 < tilePortMass2 T st a →
      tilePortMass2 T st a = 0 := fun h a ha => le_antisymm (not_lt.1 ha) (h.mass2_nn a)
  have hV0 : ∀ a ∈ V, tilePortMass2 T pre a = 0 := fun a ha => by rw [hZ.mass, ite_eq_left ha]
  have hnS : ∀ a, ¬ (0 < tilePortMass2 T pre a ∧ a ∉ V) → tilePortMass2 T pre a = 0 := fun a ha => by
    by_cases hV : a ∈ V
    · exact hV0 a hV
    · exact hz hI' a fun h => ha ⟨h, hV⟩
  have h0 : ∀ a ∉ V, ¬ (0 < tilePortMass2 T pre a ∧ a ∉ V) → tilePortMass2 T st a = 0 := fun a hV ha => by
    have := hnS a ha
    rwa [hZ.mass, ite_eq_right hV] at this
  have hw0 : ∀ a ∉ V, ¬ (0 < tilePortMass2 T pre a ∧ a ∉ V) →
      ∀ b, GapAPre.portW T st a b = 0 ∧ GapAPre.portW T st b a = 0 := fun a hV ha b =>
    ⟨GapAPre.portW_zero (Or.inl (h0 a hV ha)), GapAPre.portW_zero (Or.inr (h0 a hV ha))⟩
  have hw1 : ∀ a, ¬ (0 < tilePortMass2 T pre a ∧ a ∉ V) →
      ∀ b, GapAPre.portW T pre a b = 0 ∧ GapAPre.portW T pre b a = 0 := fun a ha b =>
    ⟨GapAPre.portW_zero (Or.inl (hnS a ha)), GapAPre.portW_zero (Or.inr (hnS a ha))⟩
  have hloc : locW (boxQ A₀ T) (portWt (P := P) A₀ (ofExec T pre)) =
      pullW (boxL T a0) (boxG T e) (GapAPre.portW T pre) := funext fun p => funext fun p' => hB'.pull p p'
  rw [hloc, fib_step (S := fun a => 0 < tilePortMass2 T pre a ∧ a ∉ V) (fun a ha => ha.2) hw0 hw1
    (GapAPre.portW_symm (execOK_symm hL hO')) hE.2.2.1 hB.fib hB'.fib f]
  congr 1
  · -- the averages may be replaced by `boxF`
    unfold stepW GapAPre.gForm
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hF : ∀ a, (0 < tilePortMass2 T pre a ∧ a ∉ V) →
        boxF T e a0 f v a = fibAvg (boxL T a0) (boxG T e) f a ∨
          ((∀ b, GapAPre.portW T pre a b = 0 ∧ GapAPre.portW T pre b a = 0) ∧
            ∀ b, GapAPre.portW T st a b = 0 ∧ GapAPre.portW T st b a = 0) := fun a _ => by
      by_cases h1 : fibSum (boxL (A₀ := A₀) T a0) (boxG T e) a = 1
      · exact Or.inl (ite_eq_left h1)
      · have h2 := (hB.fib a).resolve_left h1
        have h3 := (hB'.fib a).resolve_left h1
        exact Or.inr ⟨fun b => ⟨h3.1 b, h3.2 b⟩, fun b => ⟨h2.1 b, h2.2 b⟩⟩
    by_cases hab : (0 < tilePortMass2 T pre a ∧ a ∉ V) ∧ (0 < tilePortMass2 T pre b ∧ b ∉ V)
    swap
    · unfold GapAPre.recW2; rw [ite_eq_right hab, zero_mul, zero_mul]
    rcases hF a hab.1 with h1 | ⟨h1, h2⟩
    · rcases hF b hab.2 with h3 | ⟨h3, h4⟩
      · rw [h1, h3]
      · have : GapAPre.recW2 (fun a => 0 < tilePortMass2 T pre a ∧ a ∉ V) V (GapAPre.portW T st)
            (GapAPre.portW T pre) a b = 0 := by
          unfold GapAPre.recW2
          rw [ite_eq_left hab, (h3 a).2, (h4 a).2, Finset.sum_eq_zero fun u _ =>
            Finset.sum_eq_zero fun v _ => by rw [(h4 v.1).2, mul_zero]]
          ring
        rw [this, zero_mul, zero_mul]
    · have : GapAPre.recW2 (fun a => 0 < tilePortMass2 T pre a ∧ a ∉ V) V (GapAPre.portW T st)
          (GapAPre.portW T pre) a b = 0 := by
        unfold GapAPre.recW2
        rw [ite_eq_left hab, (h1 b).1, (h2 b).1, Finset.sum_eq_zero fun u _ =>
          Finset.sum_eq_zero fun v _ => by rw [(h2 u.1).1, zero_mul, zero_mul]]
        ring
      rw [this, zero_mul, zero_mul]
  · unfold stepVar tileRow
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    by_cases ha : 0 < tilePortMass2 T pre a
    · have hV : a ∉ V := fun h => absurd ha (by rw [hV0 a h]; exact lt_irrefl _)
      rw [ite_eq_left ha, hE.2.2.2 a hV]
    · rw [ite_eq_right ha]
      have h1 : ∀ b, GapAPre.portW T pre a b = 0 := fun b => (hw1 a (fun h => ha h.1) b).1
      have h2 : ∀ b, redW V (GapAPre.portW T st) a b = 0 := fun b => by
        have h3 := recW2_eq_sub (S := fun a => 0 < tilePortMass2 T pre a ∧ a ∉ V) (V := V)
          (fun a ha => ha.2) hw0 hw1 a b
        have h4 : GapAPre.recW2 (fun a => 0 < tilePortMass2 T pre a ∧ a ∉ V) V (GapAPre.portW T st)
            (GapAPre.portW T pre) a b = 0 := by
          unfold GapAPre.recW2; exact ite_eq_right fun h => ha h.1.1
        rw [h4, h1] at h3; linarith
      rw [Finset.sum_eq_zero fun b _ => h1 b, Finset.sum_eq_zero fun b _ => h2 b, sub_zero]

/-! ### The variance term of a trial -/

/-- The variance term depends on the new state through its mass state only. -/
lemma stepVar_congr {e : Torus3D H.L → ℝ} {a0 : PortIdx T} {st pre st' : TileExecState P H T}
    (hO : ExecOK T pre) (hO' : ExecOK T st') (hI : SlotInv T e pre) (hI' : SlotInv T e st')
    (h : ofExec T st' = ofExec T pre) (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) :
    stepVar T e a0 st st' f = stepVar T e a0 st pre f := by
  unfold stepVar tileRow
  rw [mass2_congr_exec hI hI' h, portW_congr_exec hO hO' hI hI' h]

/-- At a slot the fibre has one global port, so there is no variance. -/
lemma fibVar_slot (e : Torus3D H.L → ℝ) (a0 : PortIdx T) {a : PortIdx T}
    (hs : portSite T a ∈ T.slotList) (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) :
    fibVar (boxL T a0) (boxG T e) f a = 0 := by
  classical
  have hG0 : ∀ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}, portSiteOf p ∉ T.Q_0 → boxG T e p = 0 :=
    fun p hp => ite_eq_right hp
  have hbit : ∀ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}, ∀ hp : portSiteOf p ∈ T.Q_0, boxL T a0 p = a →
      portSiteOf p = portSite T a ∧ (isBitP p ↔ portIsBit T a = true) := fun p hp h => by
    have h1 : portSiteOf p = portSite T a := by rw [← h, boxL_site a0 hp]
    refine ⟨h1, ?_⟩
    rw [boxL_eq a0 hp] at h
    rw [← h]
    unfold liftPort
    by_cases hb : isBitP p
    · rw [ite_eq_left ⟨h1 ▸ hs, hb⟩]; simp [hb]
    · rw [ite_eq_right fun h' => hb h'.2]; simp [hb]
  have huniq : ∀ p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}, portSiteOf p ∈ T.Q_0 → portSiteOf p' ∈ T.Q_0 →
      boxL T a0 p = a → boxL T a0 p' = a → p = p' := fun p p' hp hp' h h' => by
    obtain ⟨h1, h2⟩ := hbit p hp h
    obtain ⟨h3, h4⟩ := hbit p' hp' h'
    have h5 := h1.trans h3.symm
    have h6 := h2.trans h4.symm
    rcases p with i | i <;> rcases p' with j | j
    · exact congrArg Sum.inl (Subtype.ext h5)
    · exact (h6.1 trivial).elim
    · exact (h6.2 trivial).elim
    · exact congrArg Sum.inr (Subtype.ext h5)
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : boxL T a0 p = a
  swap
  · exact ite_eq_right hp
  rw [ite_eq_left hp]
  by_cases hQ : portSiteOf p ∈ T.Q_0
  swap
  · rw [hG0 p hQ, zero_mul]
  have hg : boxG T e p = 1 := by
    unfold boxG liftGam
    rw [ite_eq_left hQ, ite_eq_left ((hbit p hQ hp).1 ▸ hs), norm_one, one_pow]
  have hav : fibAvg (boxL T a0) (boxG T e) f a = f p := by
    unfold fibAvg
    rw [Finset.sum_eq_single p (fun p' _ hne => ?_) (by simp), ite_eq_left hp, hg, Complex.ofReal_one,
      one_mul]
    by_cases h' : boxL T a0 p' = a
    · rw [ite_eq_left h', hG0 p' fun hQ' => hne (huniq p' p hQ' hQ h' hp), Complex.ofReal_zero, zero_mul]
    · exact ite_eq_right h'
  rw [hav, sub_self, norm_zero]; ring

section Trial

variable {c : FarConst} {st0 : GlobalStageState H.L}
  {mass0 : Torus3D H.L → ℝ} {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}
  {base : Torus3D H.L → ℂ} {kM : ℕ}

/-- **The variance terms telescope**: a bound `ρ` for the change of the row sum of every port off the
slots, as long as it is alive, bounds the sum over the steps. -/
theorem stepVar_sum_le (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM) (a0 : PortIdx T) {k : ℕ}
    (hk : k ≤ kM) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hrow : ∀ j ≤ k, ∀ a, 0 < tilePortMass2 T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) a →
      portSite T a ∉ T.slotList →
      |tileRow T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) a -
        tileRow T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω) a| ≤ ρ)
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) :
    |∑ j ∈ Finset.range k, stepVar T mass0 a0 (runTileFreeM T st0 mass0 σ₀ A_pass j ω)
        (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω) f| ≤
      ρ * ∑ a, fibVar (boxL T a0) (boxG T mass0) f a := by
  classical
  have hS : ∀ j ≤ kM, SlotInv T mass0 (runTileFreeM T st0 mass0 σ₀ A_pass j ω) := fun j hj =>
    slotInv_run h.slot_one h.two (hj.trans h.le) (h.no_alarm j hj)
  have hmono : ∀ j < k, ∀ a, 0 < tilePortMass2 T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω) a →
      0 < tilePortMass2 T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) a := fun j hj a ha => by
    have hj1 : j < kM := hj.trans_le hk
    rcases trial_step_cases h hj1 with ⟨h1, -, -⟩ | ⟨pre, V, Z, h1, -, h3, h4, -⟩
    · rwa [mass2_congr_exec (hS j hj1.le) (hS (j + 1) hj1) h1] at ha
    · rw [mass2_congr_exec h3 (hS (j + 1) hj1) h4, h1.mass] at ha
      split_ifs at ha with hV
      · exact absurd ha (lt_irrefl _)
      · exact ha
  unfold stepVar
  rw [Finset.sum_comm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  by_cases hs : portSite T a ∈ T.slotList
  · simp [fibVar_slot mass0 a0 hs f]
  rw [← Finset.mul_sum, abs_mul, abs_of_nonneg (fibVar_nonneg (boxG_nn mass0) f a), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (fibVar_nonneg (boxG_nn mass0) f a)
  exact alive_telescope (fun j a => 0 < tilePortMass2 T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) a)
    (fun j a => tileRow T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) a) hρ (fun j hj => hmono j hj a)
    fun j hj ha => hrow j hj a ha hs

/-- **Bound of the summed step forms for the run over `K`**, at every good prefix. -/
theorem rec_form_leK (hL : 3 ≤ H.L) (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM)
    {K : Finset (Torus3D H.L)} :
    ∃ W : ℕ → PortIdx T → PortIdx T → ℝ,
      (∀ k < kM, StepW T mass0 (runTileFreeM T st0 mass0 σ₀ A_pass k ω)
        (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω) (W k)) ∧
      ∀ k ≤ kM, GapAL.prefixGood T (fun j => runTilePrefixK T K st0 mass0 σ₀ A_pass j ω) k →
        ∀ f v, |∑ j ∈ Finset.range k, GapAPre.gForm (W j) f| ≤
          (1 / 2 : ℝ) * T.t ^ (Freedman.aStarPar / 2) * GapAL.tEnergy T f v := by
  obtain ⟨W, h1, h2⟩ := rec_form_le hL h
  refine ⟨W, h1, fun k hk hg => h2 k hk ?_⟩
  have h3 := hg.2 k le_rfl
  dsimp only at h3
  rwa [runTilePrefixK_eq_free T st0 mass0 σ₀ A_pass ω hg.1] at h3

end Trial

end

end Anderson3D.GapALegalForm
