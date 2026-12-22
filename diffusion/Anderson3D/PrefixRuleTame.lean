import Anderson3D.PrefixRuleModel
import Anderson3D.PrefixLimInv

/-!
# The site data of a stored trial converge

If the discrete parameters and the entering discrete state are eventually constant and the real ones are tame, then so is the
state of the model of `PrefixRuleModel` after `n` steps (`stable_drun`, `tame_rrun`). The steps contain two kinds of divisions: by the
length `ℓ` in an auxiliary step, and by `1 - Δ r` in a flip. `Low` is the lower bound which they need; for the stored run it is proved
in `PrefixRuleTrial`.
-/

namespace Anderson3D.PrefixRule

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.PrefixTree Anderson3D.PrefixLim
open AndersonTools

noncomputable section

variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ}

/-! ## Arithmetic -/

section Arith

variable {A : Type*} [TopologicalSpace A] {F G : ℝ → X → A}

lemma tame_add [Add A] [ContinuousAdd A] (h : TameOn l C F) (h' : TameOn l C G) : TameOn l C fun κ x => F κ x + G κ x :=
  h.map₂ h' continuous_add

lemma tame_mul [Mul A] [ContinuousMul A] (h : TameOn l C F) (h' : TameOn l C G) : TameOn l C fun κ x => F κ x * G κ x :=
  h.map₂ h' continuous_mul

lemma tame_sub [Sub A] [ContinuousSub A] (h : TameOn l C F) (h' : TameOn l C G) : TameOn l C fun κ x => F κ x - G κ x :=
  h.map₂ h' continuous_sub

lemma tame_ofReal {F : ℝ → X → ℝ} (h : TameOn l C F) : TameOn l C fun κ x => (F κ x : ℂ) :=
  h.map_continuous Complex.continuous_ofReal

lemma tame_sum {ι : Type*} [Finite ι] [AddCommMonoid A] [ContinuousAdd A] (s : Finset ι) {F : ι → ℝ → X → A}
    (h : ∀ i, TameOn l C (F i)) : TameOn l C fun κ x => ∑ i ∈ s, F i κ x :=
  (TameOn.pi h).map_continuous (g := fun v : ι → A => ∑ i ∈ s, v i) (continuous_finsetSum _ fun i _ => continuous_apply i)

lemma tame_cond (p : Prop) [Decidable p] (h : TameOn l C F) (h' : TameOn l C G) : TameOn l C fun κ x => if p then F κ x else G κ x := by
  by_cases hp : p
  · simpa only [ite_eq_left hp] using h
  · simpa only [ite_eq_right hp] using h'

end Arith

variable {W : Type*}

/-- Real parameters which converge. -/
structure TameP (l : ℝ → Filter X) (C : Set ℝ) (p : ℝ → X → TrR) : Prop where
  t : TameOn l C fun κ x => (p κ x).t
  w : TameOn l C fun κ x => (p κ x).w
  q : TameOn l C fun κ x => (p κ x).q
  mag : TameOn l C fun κ x => (p κ x).mag
  σ : TameOn l C fun κ x => (p κ x).σ

/-- Site data which converge. -/
structure TameR (l : ℝ → Filter X) (C : Set ℝ) (ρ : ℝ → X → MR W) : Prop where
  a : ∀ i, TameOn l C fun κ x => (ρ κ x).a i
  ℓ : ∀ i, TameOn l C fun κ x => (ρ κ x).ℓ i
  r : ∀ i, TameOn l C fun κ x => (ρ κ x).r i
  sA : ∀ i, TameOn l C fun κ x => (ρ κ x).sA i
  m : ∀ i, TameOn l C fun κ x => (ρ κ x).m i
  cum : ∀ i, TameOn l C fun κ x => (ρ κ x).cum i

lemma TameP.mono {p : ℝ → X → TrR} (h : TameP l C p) (hC : C' ⊆ C) : TameP l C' p :=
  ⟨h.t.mono hC, h.w.mono hC, h.q.mono hC, h.mag.mono hC, h.σ.mono hC⟩

lemma TameR.mono {ρ : ℝ → X → MR W} (h : TameR l C ρ) (hC : C' ⊆ C) : TameR l C' ρ :=
  ⟨fun i => (h.a i).mono hC, fun i => (h.ℓ i).mono hC, fun i => (h.r i).mono hC, fun i => (h.sA i).mono hC, fun i => (h.m i).mono hC,
    fun i => (h.cum i).mono hC⟩

lemma TameR.bind {S : Type*} [Countable S] {d : ℝ → X → S} (h : StableOn l C d) {G : S → ℝ → X → MR W}
    (hG : ∀ s, TameR l {κ ∈ C | ∀ᶠ x in l κ, d κ x = s} (G s)) : TameR l C fun κ x => G (d κ x) κ x where
  a i := TameOn.bind (G := fun s κ x => (G s κ x).a i) h fun s => (hG s).a i
  ℓ i := TameOn.bind (G := fun s κ x => (G s κ x).ℓ i) h fun s => (hG s).ℓ i
  r i := TameOn.bind (G := fun s κ x => (G s κ x).r i) h fun s => (hG s).r i
  sA i := TameOn.bind (G := fun s κ x => (G s κ x).sA i) h fun s => (hG s).sA i
  m i := TameOn.bind (G := fun s κ x => (G s κ x).m i) h fun s => (hG s).m i
  cum i := TameOn.bind (G := fun s κ x => (G s κ x).cum i) h fun s => (hG s).cum i

lemma TameR.diag {p : ℝ → X → TrR} {ρ : ℝ → X → MR W} (hp : TameP l C p) (h : TameR l C ρ) (k : W → SiteKind) (i : W) :
    TameOn l C fun κ x => (ρ κ x).diag (p κ x) k i := by
  unfold MR.diag
  have h1 := tame_ofReal (h.a i)
  have h2 := tame_sub h1 (tame_mul (tame_ofReal (tame_mul (h.m i) hp.t)) (h.r i))
  cases k i
  · exact h2
  · exact h2
  · exact h1

/-- Lower bounds for the divisions of one step. -/
def Low (e : Ev W) (ρ : MR W) (c : ℝ) : Prop :=
  match e with
  | .aux x _ => c ≤ ρ.ℓ x
  | .flip x _ => c ≤ (ρ.r x).im
  | _ => True

lemma Low.mono {e : Ev W} {ρ : MR W} {a b : ℝ} (h : Low e ρ b) (hab : a ≤ b) : Low e ρ a := by
  cases e
  · trivial
  · trivial
  · exact hab.trans h
  · trivial
  · trivial
  · exact hab.trans h

variable [DecidableEq W]

/-- **One step keeps convergence**, for a fixed event. -/
theorem tame_rstep [∀ κ, NeBot (l κ)] {p : ℝ → X → TrR} {ρ : ℝ → X → MR W} (hp : TameP l C p) (h : TameR l C ρ) (k : W → SiteKind)
    (e : Ev W) (hl : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, Low e (ρ κ x) c) : TameR l C fun κ x => rstep (p κ x) k e (ρ κ x) := by
  cases e with
  | none => exact h
  | quiet => exact h
  | abort => exact h
  | aux x ξ =>
    have hwt := tame_mul hp.w hp.t
    have hs : TameOn l C fun κ x => Real.sqrt ((p κ x).w * (p κ x).t) := hwt.map_continuous Real.continuous_sqrt
    have hlow : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ y in l κ, c ≤ ‖((ρ κ y).ℓ x : ℂ)‖ := fun κ hκ => by
      obtain ⟨c, hc, h1⟩ := hl κ hκ
      exact ⟨c, hc, h1.mono fun y hy => by
        rw [Complex.norm_real]
        exact (show c ≤ (ρ κ y).ℓ x from hy).trans (le_abs_self _)⟩
    refine ⟨fun i => ?_, h.ℓ, h.r, h.sA, fun i => ?_, fun i => ?_⟩
    · exact tame_cond _ (tame_add (h.a x) (tame_mul (tame_mul (.const _) (h.ℓ x)) hs)) (h.a i)
    · exact tame_cond _ hp.q (h.m i)
    · exact tame_add (h.cum i) (tame_cond _ (tame_mul (tame_ofReal (h.ℓ x)) (tame_add (tame_ofReal (tame_mul (.const _) hs))
        (tame_div (tame_mul (tame_ofReal hwt) (h.r x)) (tame_ofReal (h.ℓ x)) hlow))) (.const _))
  | casc Z M f =>
    have hs : ∀ i, TameOn l C fun κ y => (p κ y).σ * Anderson3D.signVal (f i) := fun i => tame_mul hp.σ (.const _)
    refine ⟨fun i => ?_, h.ℓ, h.r, h.sA, fun i => ?_, fun i => ?_⟩
    · exact tame_cond _ (hs i) (h.a i)
    · exact tame_cond _ (.const _) (h.m i)
    · exact tame_add (h.cum i) (tame_cond _ (tame_sub (tame_ofReal (hs i)) (h.diag hp k i)) (.const _))
  | flip x s' =>
    have ha' : TameOn l C fun κ y => Anderson3D.signVal s' * (p κ y).mag := tame_mul (.const _) hp.mag
    have hΔ := tame_sub ha' (h.a x)
    have h1 := tame_div_one_sub hΔ (h.r x) hl
    -- the factor `1 / (1 - Δ r)`
    have hden : TameOn l C fun κ y => (1 : ℂ) / (1 - ((Anderson3D.signVal s' * (p κ y).mag - (ρ κ y).a x : ℝ) : ℂ) * (ρ κ y).r x) := by
      refine (tame_add (.const 1) (tame_mul (tame_ofReal hΔ) h1)).congr fun κ hκ => ?_
      obtain ⟨c, hc, h2⟩ := hl κ hκ
      filter_upwards [h2] with y hy
      have h3 := one_sub_mul_ne_zero (Anderson3D.signVal s' * (p κ y).mag - (ρ κ y).a x)
        (hc.trans_le (show c ≤ ((ρ κ y).r x).im from hy))
      field_simp
      ring
    refine ⟨fun i => ?_, h.ℓ, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · exact tame_cond _ ha' (h.a i)
    · exact tame_cond _ h1 (h.r i)
    · refine tame_cond _ ((tame_mul (h.sA x) hden).congr fun κ _ => .of_forall fun y => ?_) (h.sA i)
      exact mul_one_div _ _
    · exact tame_cond _ hp.q (h.m i)
    · have hA : TameOn l C fun κ y => Replay.A_coupled ((ρ κ y).a x) (p κ y).t ((ρ κ y).r x) := by
        unfold Replay.A_coupled
        exact tame_sub (tame_add (.const 1) (tame_mul (tame_mul (.const 2) (tame_ofReal (h.a x))) (h.r x)))
          (tame_mul (tame_ofReal hp.t) ((h.r x).map_continuous (continuous_pow 2)))
      refine tame_add (h.cum i) (tame_cond _ ((tame_mul (tame_mul hA (tame_ofReal hΔ)) hden).congr
        fun κ _ => .of_forall fun y => ?_) (.const _))
      exact mul_one_div _ _

/-! ## The run -/

/-- An event is finitely much data. -/
def evCode : Ev W → Fin 6 × Option W × Bool × Finset W × Finset W × (W → Bool)
  | .none => (0, Option.none, false, ∅, ∅, fun _ => false)
  | .quiet => (1, Option.none, false, ∅, ∅, fun _ => false)
  | .aux x ξ => (2, some x, ξ, ∅, ∅, fun _ => false)
  | .abort => (3, Option.none, false, ∅, ∅, fun _ => false)
  | .casc Z M f => (4, Option.none, false, Z, M, f)
  | .flip x s => (5, some x, s, ∅, ∅, fun _ => false)

omit [DecidableEq W] in
lemma evCode_injective : Function.Injective (evCode : Ev W → _) := by
  intro a b h
  cases a <;> cases b <;> simp_all [evCode]

instance [Finite W] : Finite (Ev W) := Finite.of_injective _ evCode_injective

variable [Fintype W]

omit [DecidableEq W] [Fintype W] in
lemma stable_map₂ {S S' S'' : Type*} {d : ℝ → X → S} {d' : ℝ → X → S'} (h : StableOn l C d) (h' : StableOn l C d') (g : S → S' → S'') :
    StableOn l C fun κ x => g (d κ x) (d' κ x) := (h.prodMk h').map fun y => g y.1 y.2

/-- **The discrete state after `n` steps is stable.** -/
theorem stable_drun {p : ℝ → X → TrD W} {d : ℝ → X → MD W} (hp : StableOn l C p) (hd : StableOn l C d) (n : ℕ) :
    StableOn l C fun κ x => drun (p κ x) (d κ x) n := stable_map₂ hp hd fun p d => drun p d n

/-- **The site data after `n` steps are tame**, if the divisors of the first `n` steps stay away from `0`. -/
theorem tame_rrun [∀ κ, NeBot (l κ)] {p : ℝ → X → TrD W} {d : ℝ → X → MD W} (hp : StableOn l C p) (hd : StableOn l C d)
    {pR : ℝ → X → TrR} {ρ : ℝ → X → MR W} (hpR : TameP l C pR) (hρ : TameR l C ρ) (n : ℕ)
    (hl : ∀ j < n, ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ,
      Low (ev (p κ x) (drun (p κ x) (d κ x) j)).1 (rrun (p κ x) (pR κ x) (d κ x) (ρ κ x) j) c) :
    TameR l C fun κ x => rrun (p κ x) (pR κ x) (d κ x) (ρ κ x) n := by
  induction n with
  | zero => exact hρ
  | succ n ih =>
    have h1 := ih fun j hj => hl j (by omega)
    have h2 : StableOn l C fun κ x => ((drun (p κ x) (d κ x) n).kind, (ev (p κ x) (drun (p κ x) (d κ x) n)).1) :=
      stable_map₂ hp (stable_drun hp hd n) fun p d => (d.kind, (ev p d).1)
    refine TameR.bind (G := fun s κ x => rstep (pR κ x) s.1 s.2 (rrun (p κ x) (pR κ x) (d κ x) (ρ κ x) n)) h2 fun s => ?_
    refine tame_rstep (hpR.mono fun κ hκ => hκ.1) (h1.mono fun κ hκ => hκ.1) s.1 s.2 fun κ hκ => ?_
    obtain ⟨c, hc, h3⟩ := hl n (Nat.lt_succ_self n) κ hκ.1
    refine ⟨c, hc, ?_⟩
    filter_upwards [h3, hκ.2] with x h4 h5
    rwa [← h5]

end

end Anderson3D.PrefixRule
