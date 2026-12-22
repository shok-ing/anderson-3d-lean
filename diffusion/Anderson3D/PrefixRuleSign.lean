import Anderson3D.PrefixTree
import Anderson3D.StageState

/-!
# Where the sign of a record is read

The value `a` of a coupled or terminal site has a sign with a gap: it is a report `± reportMag` or `± σ`. At an auxiliary site it is a real
number which may tend to `0`. The rules read the sign of `a`

* at a coupled slot of a trial, and at sites which a late cascade of a trial reaches: these are coupled, or were converted in the same
  sweep and are not pending;
* at a pivot of the clearing step, which is coupled;
* in the environment, off the auxiliary sites.

So the predicates on records ask for the stability of `sgnR`, the sign off auxiliary sites, and of nothing else.

* `sgnR` : the sign of a record, `false` at an auxiliary site;
* `sread` : the sites where a trial reads the sign;
* `stableOn_pos_of_gap`, `stableOn_nonneg_of_gap`, `stableOn_and_nonneg` : the sign of a convergent quantity with a gap at `0` is stable;
* `stable_sread` : the sign is stable at the sites where a trial reads it.
-/

namespace Anderson3D.PrefixRule

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.PrefixTree

noncomputable section

instance : Finite SiteKind :=
  Finite.of_injective (fun k : SiteKind => (match k with | .coupled => 0 | .auxiliary => 1 | .terminal => 2 : Fin 3)) fun a b h => by
    cases a <;> cases b <;> simp_all

/-- **The sign of a record**, read off the auxiliary sites only. -/
def sgnR (d : SiteData) : Bool := decide (d.kind ≠ .auxiliary ∧ 0 < d.a)

lemma sgnR_of {d : SiteData} (h : d.kind ≠ .auxiliary) : sgnR d = decide (0 < d.a) := by simp [sgnR, h]

lemma sgnR_aux {d : SiteData} (h : d.kind = .auxiliary) : sgnR d = false := by simp [sgnR, h]

/-- The sites at which a trial may read the saved sign. `lt` : the trial is in the late regime and the stage is not the first. -/
def sread (lt : Bool) (k : SiteKind) (pd : Bool) : Bool :=
  match k with
  | .terminal => false
  | .coupled => true
  | .auxiliary => lt && !pd

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ}

/-- **The sign of a convergent quantity with a gap at `0`** is stable. -/
theorem stableOn_sign_of_gap {a : ℝ → X → ℝ} (ha : TameOn l C a) (h : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, a κ x = 0 ∨ c ≤ |a κ x|) :
    StableOn l C fun κ x => (decide (0 < a κ x), decide (0 ≤ a κ x)) := by
  obtain ⟨N, B, hN, -, h1⟩ := ha
  refine ⟨N, hN, fun κ hκ hn => ?_⟩
  obtain ⟨y, -, hy⟩ := h1 κ hκ hn
  obtain ⟨c, hc, h2⟩ := h κ hκ
  rcases lt_trichotomy y 0 with h0 | h0 | h0
  · refine ⟨(false, false), (hy.eventually_lt_const h0).mono fun x hx => ?_⟩
    dsimp only
    rw [decide_eq_false (not_lt.2 hx.le), decide_eq_false (not_le.2 hx)]
  · rw [h0] at hy
    have h3 : ∀ᶠ x in l κ, |a κ x| < c := (by simpa using hy.abs : Tendsto (fun x => |a κ x|) (l κ) (𝓝 0)).eventually_lt_const hc
    refine ⟨(false, true), ?_⟩
    filter_upwards [h2, h3] with x h4 h5
    rw [h4.resolve_right (not_le.2 h5), decide_eq_false (lt_irrefl _), decide_eq_true le_rfl]
  · refine ⟨(true, true), (hy.eventually_const_lt h0).mono fun x hx => ?_⟩
    dsimp only
    rw [decide_eq_true hx, decide_eq_true hx.le]

theorem stableOn_pos_of_gap {a : ℝ → X → ℝ} (ha : TameOn l C a) (h : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, a κ x = 0 ∨ c ≤ |a κ x|) :
    StableOn l C fun κ x => decide (0 < a κ x) := (stableOn_sign_of_gap ha h).map Prod.fst

theorem stableOn_nonneg_of_gap {a : ℝ → X → ℝ} (ha : TameOn l C a) (h : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, a κ x = 0 ∨ c ≤ |a κ x|) :
    StableOn l C fun κ x => decide (0 ≤ a κ x) := (stableOn_sign_of_gap ha h).map Prod.snd

/-- `0 ≤ a` where `p` holds, for instance at the pivots: there `a ^ 2 = lam ^ 2 - t` gives the gap. -/
theorem stableOn_and_nonneg {p : ℝ → X → Prop} [∀ κ x, Decidable (p κ x)] {a : ℝ → X → ℝ} (hp : StableOn l C fun κ x => decide (p κ x))
    (ha : TameOn l C a) (h : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, p κ x → a κ x = 0 ∨ c ≤ |a κ x|) :
    StableOn l C fun κ x => decide (p κ x ∧ 0 ≤ a κ x) := by
  refine (StableOn.bind hp (G := fun b κ x => b && decide (0 ≤ a κ x)) fun b => ?_).congr fun κ _ => .of_forall fun x => by simp
  cases b
  · simpa using stableOn_const false
  · simp only [Bool.true_and]
    refine stableOn_nonneg_of_gap (ha.mono fun κ hκ => hκ.1) fun κ hκ => ?_
    obtain ⟨c, hc, h1⟩ := h κ hκ.1
    exact ⟨c, hc, by filter_upwards [h1, hκ.2] with x h2 h3; exact h2 (of_decide_eq_true h3)⟩

/-- **The sign where a trial reads it** is stable: at coupled sites by the predicate on records, at converted sites which are not
pending by the gap. -/
theorem stable_sread {lt : ℝ → X → Bool} {d : ℝ → X → SiteData} (hl : StableOn l C lt) (hk : StableOn l C fun κ x => (d κ x).kind)
    (hp : StableOn l C fun κ x => (d κ x).pending) (hs : StableOn l C fun κ x => sgnR (d κ x)) (ha : TameOn l C fun κ x => (d κ x).a)
    (h : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, lt κ x = true → (d κ x).kind = .auxiliary → (d κ x).pending = false → c ≤ |(d κ x).a|) :
    StableOn l C fun κ x => sread (lt κ x) (d κ x).kind (d κ x).pending && decide (0 < (d κ x).a) := by
  refine StableOn.bind (hl.prodMk (hk.prodMk hp)) (G := fun q κ x => sread q.1 q.2.1 q.2.2 && decide (0 < (d κ x).a)) fun q => ?_
  obtain ⟨b, k, pd⟩ := q
  cases k with
  | terminal => simpa [sread] using stableOn_const false
  | coupled =>
    refine (hs.mono fun κ hκ => hκ.1).congr fun κ hκ => hκ.2.mono fun x hx => ?_
    simp only [Prod.mk.injEq] at hx
    rw [sgnR_of (by rw [hx.2.1]; decide)]; simp [sread]
  | auxiliary =>
    by_cases hb : (b && !pd) = true
    · simp only [sread, hb, Bool.true_and]
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hb
      refine stableOn_pos_of_gap (ha.mono fun κ hκ => hκ.1) fun κ hκ => ?_
      obtain ⟨c, hc, h1⟩ := h κ hκ.1
      refine ⟨c, hc, ?_⟩
      filter_upwards [h1, hκ.2] with x h2 h3
      simp only [Prod.mk.injEq] at h3
      exact .inr (h2 (h3.1.trans hb.1) h3.2.1 (h3.2.2.trans hb.2))
    · simp only [sread, Bool.eq_false_iff.2 hb, Bool.false_and]
      exact stableOn_const false

end

end Anderson3D.PrefixRule
