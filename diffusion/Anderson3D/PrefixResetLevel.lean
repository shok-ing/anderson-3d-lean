import Anderson3D.PrefixResetIm
import Anderson3D.PrefixCommitCuts

/-!
# The damping of the levels of a stored reset at a representative energy

A representative energy `e` may be a cut of far sites, so the run is not known to be legal at `e` itself. But the records at `e` are
those at all energies slightly to the left of `e`, and there the run is legal.

* `exists_left` : an energy to the left of `e`, off a finite set and in the same cell of it as `e`;
* `ResetRoot` : the exact state at the root of a stored reset, for the records `r` (this is what `first_of_root` and
  `secondNear_of_precision` supply);
* `ResetGood` : what the limit needs at `e`: the metric condition, lower bounds of the lengths and of the stored damping, and
  the damping of all levels which the value at `y` reads, if `e` is no cut of `y`;
* `exists_resetGood` : **`ResetGood` at every energy of the band** from `ResetRoot` at every energy off a finite set.
-/

namespace Anderson3D.PrefixReset

open Set Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.GapALegal Anderson3D.GapCRow
open Anderson3D.SweepReset Anderson3D.GapAReset2 Anderson3D.GapLoc Anderson3D.PrefixCommit Anderson3D.PrefixTree
open AndersonTools

noncomputable section

/-- **To the left of `e`** there are energies off `F` in the same cell. -/
lemma exists_left {u v e : ℝ} (he : e ∈ Ioo u v) (F : Finset ℝ) : ∃ E ∈ Ioo u v, E ∉ F ∧ Replay.sameCell F E e := by
  have h1 := le_cellLo (u := u) (F := F) (E := e)
  have h2 := cellLo_lt (F := F) he.1
  have h3 : ∀ c ∈ F, c < e → c < (cellLo u F e + e) / 2 := fun c hc h => by
    have := le_cellLo_of (u := u) hc h
    linarith
  refine ⟨(cellLo u F e + e) / 2, ⟨by linarith, by linarith [he.2]⟩, fun hc => ?_, fun c hc => ⟨fun h => by linarith, h3 c hc⟩⟩
  exact lt_irrefl _ (h3 _ hc (by linarith))

variable {L : ℕ} [NeZero L]

/-- **The exact state at the root of a stored reset** with the records `r`, at the energy `E` and the clock `t`; the stored values
are within `d` of the root. -/
structure ResetRoot (c_r A_min M_G M_A M_a M_r ρ C_met c_ell d t : ℝ) (r : Torus3D L → SRec) (E : ℝ) (S : GlobalStageState L) : Prop where
  t_eq : S.t = t
  E_eq : S.E = E
  coords : ResetCoords S c_r A_min M_G M_A M_a M_r ρ
  root : ∀ i ∈ S.activeSet, S.siteU i = 0
  ell : ∀ i ∈ S.activeSet, c_ell ≤ (S.site i).ℓ
  term : IsUnit (termBlockReal S).det
  met : ∀ x y : Torus3D L, (torusL1Dist L x y : ℝ) / 2 - C_met * t ^ (-(103 / 100 : ℝ)) ≤ collapsedDist L S.terminalSet x y
  env : EnvEq S (recEnv t E r)
  start : ∀ i ∈ S.activeSet, ‖(r i).site.rStored - (S.site i).rExact‖ ≤ d

/-- **What the limit of a stored reset needs** at the energy `e`, for the records `r` at `e`. -/
structure ResetGood (c c_ell b : ℝ) (kf : Factor) (D c_r t : ℝ) (r : Torus3D L → SRec) (e : ℝ) : Prop where
  met : ∀ x y : Torus3D L, (torusL1Dist L x y : ℝ) / 2 - b ≤ collapsedDist L (recEnv t e r).terminalSet x y
  ell : ∀ i, (r i).site.kind ≠ .terminal → c_ell ≤ (r i).site.ℓ
  stored : ∀ i, (r i).site.kind ≠ .terminal → c ≤ (r i).site.rStored.im
  level : ∀ y : Torus3D L, e ∉ resetCuts kf D c_r (recEnv t 0 r) y → ∀ (k : ℕ) (x : Torus3D L), (r x).site.kind ≠ .terminal →
    torusL1Dist L y x + k * resetRad t ≤ resetDepth D t * resetRad t →
      c ≤ (storedReset (resetBall t) k (recEnv t e r) x).im

/-- **All levels are damped at every energy of the band**, also at the energies which are cuts of far sites. The constants `κ`, `t₀` do
not depend on the depth constant, the factor, the side and the constant `c'` of the cuts. -/
theorem exists_resetGood (c_r A_min M_G M_A M_a M_r ρ C_met c_ell : ℝ) (hcr : 0 < c_r) (hAmin : 0 < A_min)
    (hMG : 0 ≤ M_G) (hMA : 0 ≤ M_A) (hMa : 0 ≤ M_a) (hMr : 0 ≤ M_r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hCmet : 0 ≤ C_met)
    (hell : 0 < c_ell) :
    ∃ κ t₀ : ℝ, 0 < κ ∧ 0 < t₀ ∧ t₀ ≤ 1 / 5 ∧
      ∀ (D c' : ℝ) (_ : 0 < c') (_ : c' ≤ c_r) (kf : Factor) (L : ℕ) [NeZero L] (_ : 3 ≤ L) (t : ℝ), 0 < t → t ≤ t₀ →
        4 * (Nat.ceil (2 * (C_met * t ^ (-(103 / 100 : ℝ)))) + 2) + 2 < L →
        ∀ {u v : ℝ} (Cu : Torus3D L → Finset ℝ) (r : ℝ → Torus3D L → SRec), NodeConst Cu r → ∀ F : Finset ℝ,
          (∀ E ∈ Ioo u v, E ∉ F → ∃ S, ResetRoot c_r A_min M_G M_A M_a M_r ρ C_met c_ell (κ / Real.log (2 / t)) t (r E) E S) →
          ∀ e ∈ Ioo u v, ResetGood (c_r / 2) c_ell (C_met * t ^ (-(103 / 100 : ℝ))) kf D c' t (r e) e := by
  obtain ⟨κ, t₀, hκ, ht₀, ht5, H⟩ := storedReset_mid c_r A_min M_G M_A M_a M_r ρ C_met hcr hAmin hMG hMA hMa hMr hρ0 hρ1 hCmet
  refine ⟨min κ (c_r / 2), t₀, by positivity, ht₀, ht5, fun D c' hc0 hc' kf L _ hL t ht htt hsz u v Cu r hC F hroot e he => ?_⟩
  have hlog : 1 ≤ Real.log (2 / t) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h8 : 8 ≤ 2 / t := by rw [le_div_iff₀ ht]; linarith
    linarith [Real.exp_one_lt_d9]
  -- the records at `e` belong to a legal state at an energy to the left, which avoids the finite set `G`
  have key : ∀ G : Finset ℝ, ∃ (E : ℝ) (S : GlobalStageState L), E ∉ G ∧ Replay.sameCell G E e ∧
      ResetRoot c_r A_min M_G M_A M_a M_r ρ C_met c_ell (min κ (c_r / 2) / Real.log (2 / t)) t (r e) E S := fun G => by
    obtain ⟨E, hE, h1, h2⟩ := exists_left he (F ∪ G ∪ Finset.univ.biUnion Cu)
    have h3 : r E = r e := funext fun x => hC x E e (sameCell_sub (fun c hc =>
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, Finset.mem_univ x, hc⟩)) h2)
    obtain ⟨S, hS⟩ := hroot E hE fun h => h1 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    exact ⟨E, S, fun h => h1 (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
      sameCell_sub (fun c hc => Finset.mem_union_left _ (Finset.mem_union_right _ hc)) h2, h3 ▸ hS⟩
  have hact : ∀ {E : ℝ} {S : GlobalStageState L}, EnvEq S (recEnv t E (r e)) → ∀ i, (r e i).site.kind ≠ .terminal → i ∈ S.activeSet :=
    fun h i hi => GapLoc.mem_active_iff.2 ((h.kind i) ▸ hi)
  obtain ⟨E₁, S₁, -, -, hS₁⟩ := key ∅
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun y hy k x hx hk => ?_⟩
  · have h1 : (recEnv t e (r e)).terminalSet = S₁.terminalSet := hS₁.env.terminal
    rw [h1]; exact hS₁.met
  · have h1 := hS₁.ell i (hact hS₁.env i hi)
    have h2 : (r e i).site.ℓ = (S₁.site i).ℓ := hS₁.env.l i
    rwa [h2]
  · have h1 := hS₁.start i (hact hS₁.env i hi)
    exact im_ge_half (h1.trans ((div_le_self (by positivity) hlog).trans (min_le_right _ _)))
      (hS₁.coords.hr_im i (hact hS₁.env i hi))
  · obtain ⟨E, S, h1, h2, hS⟩ := key (resetCuts kf D c' (recEnv t 0 (r e)) y)
    have hxa := hact hS.env x hx
    have hSt := hS.t_eq
    subst hSt
    have h3 := H D c' hc0 hc' kf L hL S (recEnv S.t e (r e)) ht (fun i hi => hell.trans_le (hS.ell i hi)) hS.term htt hS.coords hS.met hsz
      hS.root ⟨rfl, hS.env.kind, hS.env.a, hS.env.l⟩
      (fun i hi => (hS.start i hi).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by linarith))) y
      (by rw [hS.E_eq]; exact h2) (by rw [hS.E_eq]; exact h1) hy k x hxa hk
    exact im_ge_half h3 (hS.coords.hr_im x hxa)

end

end Anderson3D.PrefixReset
