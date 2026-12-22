import Anderson3D.VarStepHorizon
import Anderson3D.VarStepDiag

/-!
# One constant for each of countably many statements, along the whole sequence of horizons

`Y i c R C` is a statement about all runs of the constants `c`, with a constant `C` which may depend on `c` and on the index `i`
(a finite list of shapes, for instance). There is no bound for all `i` together on a large set of steps in general. But a
sequence of horizons can be chosen such that for each `i` one constant serves all its members.

Order of the choices: `w`, `X`, `Y`; then `D`, `N` and the interval; then a meagre set `Z` of limits to be avoided; then `t₁`, `σ`; then `q*`
outside `Z`. The bound for `σ` does not depend on `q*`, so `q*` may also be chosen after `σ` and avoid a countable (or meagre) set
which depends on `σ`. At last the set `M` of steps to be avoided, and the sequence.
-/

namespace Anderson3D.VarStep

open scoped BigOperators
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **Countably many statements along one sequence of horizons.** -/
theorem exists_horSeq_list {ι : Type*} [Countable ι] {X : Extra ha hab hb} (hX : Source X) {w : ℝ} (hw : 0 < w)
    {Y : ι → Extra ha hab hb} (hmono : ∀ i c R {N N' : ℕ}, N ≤ N' → Y i c R N → Y i c R N')
    (hY : ∀ c R N, X c R N → ∀ i, ∃ N', Y i c R N') :
    ∃ (D N : ℕ) (α β : ℝ), 0 < D ∧ α < β ∧ 3 / 4 < α ∧ 1 - w < α ∧ β < 1 ∧ ∃ Z : Set ℝ, IsMeagre Z ∧
      ∀ t₁ : ℝ, 0 < t₁ → ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₁ → ∀ qs ∈ Ioo α β, qs ∉ Z →
        ∀ (kf : Factor) (M : Set ℝ), M.Countable → ∃ S : HorSeq X D N β qs σ t₁ kf M, ∀ i, ∃ N', ∀ n, Y i (S.c n) (S.R n) N' := by
  classical
  obtain ⟨D, N, α, β, h1, h2, h3, h4, hF⟩ := exists_fat_good hX hw
  -- one choice of the constants at each good step
  have hsel : ∀ q ∈ {q | Good X q D N}, ∃ p : Σ' c : Consts4 ha hab hb, Rows c.k,
      p.1.k.q = q ∧ p.1.D = D ∧ Unif p.1 p.2 N ∧ X p.1 p.2 N := fun q ⟨c, R, h⟩ => ⟨⟨c, R⟩, h⟩
  have : Nonempty (Σ' c : Consts4 ha hab hb, Rows c.k) := by
    obtain ⟨q, ⟨c, R, -⟩, -⟩ := hF.exists_near isOpen_Ioo (x := (α + β) / 2) ⟨by linarith, by linarith⟩ one_pos
      countable_empty
    exact ⟨⟨c, R⟩⟩
  choose! sel hs1 hs2 hs3 hs4 using hsel
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  obtain ⟨Z, hZ, H⟩ := hF.exists_diag isOpen_Ioo (P := fun j N' q => ∀ i, f i = j → Y i (sel q).1 (sel q).2 N')
    fun q hq j => by
      by_cases hj : ∃ i, f i = j
      · obtain ⟨i, rfl⟩ := hj
        obtain ⟨N', hN'⟩ := hY _ _ _ (hs4 q hq) i
        exact ⟨N', fun i' hi' => hf hi' ▸ hN'⟩
      · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ hj⟩
  have hD : 0 < D := by
    obtain ⟨q, ⟨c, R, -, hc, -⟩, -⟩ := hF.exists_near isOpen_Ioo (x := (α + β) / 2) ⟨by linarith, by linarith⟩ one_pos
      countable_empty
    have := c.hD
    rw [hc] at this
    exact_mod_cast this
  refine ⟨D, N, α, β, hD, h1, h2, h3, h4, Z, hZ, fun t₁ ht₁ => ⟨sigmaOne a b N t₁, sigmaOne_pos ha hab hb hF
    (nonempty_Ioo.2 h1) ht₁, fun σ hσ0 hσ qs hqs hqZ kf M hM => ?_⟩⟩
  obtain ⟨Q', hQ', hF', hb'⟩ := H qs hqs hqZ
  -- the same constants at the steps of the sequence
  have hF2 : Fat {q | Good (fun c R N => X c R N ∧ ∃ q ∈ Q', sel q = ⟨c, R⟩) q D N} (Ioo α β) :=
    hF'.mono_left fun q hq => ⟨(sel q).1, (sel q).2, hs1 q (hQ' hq), hs2 q (hQ' hq), hs3 q (hQ' hq),
      hs4 q (hQ' hq), q, hq, rfl⟩
  obtain ⟨S⟩ := horSeq_of_fat h2 h4 hF2 hqs ht₁ hσ0 hσ kf hM
  refine ⟨⟨S.c, S.R, S.z, S.kappa, S.depth, S.unif, fun n => (S.extra n).1, S.q_lt, S.q_avoid, S.sigma, S.clock_le, S.clock_le_inv,
    S.L_ge, S.L_le, S.q_lim, S.m_lim, S.T_lim, S.reach⟩, fun i => ?_⟩
  choose q hq hqe using fun n => (S.extra n).2
  have hqq : ∀ n, (S.c n).k.q = q n := fun n => by
    have := hs1 (q n) (hQ' (hq n)); rw [hqe n] at this; exact this
  obtain ⟨N₁, δ, hδ, h6⟩ := hb' (f i)
  obtain ⟨N', hN'⟩ := bounded_along (P := fun N' q => Y i (sel q).1 (sel q).2 N') (hmono i _ _)
    (fun q hq => hY _ _ _ (hs4 q (hQ' hq)) i) hδ (fun q hq h => h6 q hq h i rfl) hq
    (by simpa only [hqq] using S.q_lim)
  refine ⟨N', fun n => ?_⟩
  have := hN' n
  rw [hqe n] at this
  exact this

end

end Anderson3D.VarStep
