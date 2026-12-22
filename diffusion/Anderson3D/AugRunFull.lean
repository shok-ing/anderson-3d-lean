import Anderson3D.AugRunMeas
import Anderson3D.AugRunStoredRun

/-!
# One choice of constants for all properties of the finished run

`exists_fullRows` : `ViolRows`, `FinR2`, `FinR8`, `FinR9`, `FinStored`, `FinTail` and `FinExact` for one choice of
constants. `q₁`, `τ`, `ℓ`, `Ex` stay free and may depend on the constant `Ct` of the tails.
-/

namespace Anderson3D.AugSweep

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.Multiscale
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Buf0
open AndersonTools

noncomputable section

theorem exists_fullRows {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ Ct : ℝ → ℝ, (∀ q, 1 ≤ Ct q) ∧ ∀ {q₁ τ : ℝ}, q₁ < 1 → 0 < τ →
      ∀ (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop), (∀ q x y z w, 0 < ℓ q x y z w) →
        (∀ q x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex q x y z w t) →
        ∃ c : Consts4 ha hab hb, q₁ ≤ c.k.q ∧ c.k.Cin = 2 * stage0Csp ∧ c.C_pre = cPre4 a b 1 (2 * stage0Csp) ∧
          (∀ z : Hz c.k, z.H.lam ≤ ℓ c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧ z.σ ≤ τ ∧
            ∀ s, Ex c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s)) ∧
          ViolRows c ∧ FinR2 c.k ∧ FinR8 c.k ∧ FinR9 c.k ∧ FinStored c ∧ FinTail (Ct c.k.q) c.k ∧ FinExact c.k := by
  have key : ∀ q : ℝ, ∃ (C ℓ₀ t₀ : ℝ) (Ex₀ : ℝ → Prop), 1 ≤ C ∧ 0 < ℓ₀ ∧ 0 < t₀ ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), Ex₀ t) ∧
      ∀ (_ : 3 / 4 < q) (_ : q < 1) (k : Consts3 ha hab hb), k.q = q → k.Cin = 2 * stage0Csp →
        (∀ z : Hz k, z.H.lam ≤ ℓ₀ ∧ ∀ s, z.H.clock s ≤ t₀ ∧ Ex₀ (z.H.clock s)) → FinTail C k ∧ FinExact k := fun q => by
    by_cases h : 3 / 4 < q ∧ q < 1
    · obtain ⟨C, ℓ₀, Ex₀, p0, p1, p2, p3⟩ := exists_finTail ha hab hb q h.1 h.2
        (mul_nonneg zero_le_two stage0Csp_nn) le_rfl
      obtain ⟨t₀, r1, r2⟩ := exists_finExact ha hab hb q h.1 h.2
      exact ⟨C, ℓ₀, t₀, Ex₀, p0, p1, r1, p2, fun _ _ k eq ei hz =>
        ⟨p3 k eq ei fun z => ⟨(hz z).1, fun s => ((hz z).2 s).2⟩, r2 k eq fun z s => ((hz z).2 s).1⟩⟩
    · exact ⟨1, 1, 1, fun _ => True, le_rfl, one_pos, one_pos, Filter.Eventually.of_forall fun _ => trivial,
        fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Ct ℓ₀ t₀ Ex₀ p0 p1 p2 p3 p4 using key
  refine ⟨Ct, p0, fun {q₁ τ} hq₁ hτ ℓ Ex hℓ hEx => ?_⟩
  obtain ⟨c, c1, c2, c3, c4, V, r2, r8, r9, rs⟩ := exists_storedRows ha hab hb hq₁ hτ
    (fun q x y z w => min (ℓ₀ q) (ℓ q x y z w)) (fun q x y z w t => (t ≤ t₀ q ∧ Ex₀ q t) ∧ Ex q x y z w t)
    (fun q x y z w => lt_min (p1 q) (hℓ q x y z w)) fun q x y z w =>
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (p2 q))).and (p3 q)).and (hEx q x y z w)
  obtain ⟨g1, g2⟩ := p4 c.k.q c.k.hq_lo c.k.hq_lt1 c.k rfl c2 fun z =>
    ⟨(c4 z).1.trans (min_le_left _ _), fun s => ((c4 z).2.2 s).1⟩
  exact ⟨c, c1, c2, c3, fun z => ⟨(c4 z).1.trans (min_le_right _ _), (c4 z).2.1, fun s => ((c4 z).2.2 s).2⟩, V, r2, r8,
    r9, rs, g1, g2⟩

end

end Anderson3D.AugSweep
