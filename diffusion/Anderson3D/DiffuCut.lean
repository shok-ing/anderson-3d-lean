import Anderson3D.DiffuIface

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: restriction of the retained pairs to the energy window

`RunData.cut`: the same runs, with `S n` replaced by its part over the window `(u, v)`. `Good.cut`: all properties persist.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped BigOperators Matrix ENNReal

noncomputable section

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ pr : ℕ → ℝ}

/-- Retained pairs over the window only. -/
def cut (R : RunData σ u v) : RunData σ u v := { R with S := fun n => R.S n ∩ {z | z.2 ∈ Ioo u v} }

lemma cut_sub {n : ℕ} {z : R.Ω × ℝ} (h : z ∈ R.cut.S n) : z ∈ R.S n := h.1

lemma cut_win (n : ℕ) (z : R.Ω × ℝ) (h : z ∈ R.cut.S n) : z.2 ∈ Ioo u v := h.2

lemma MeanLe.cut {n : ℕ} {f : R.Ω → ℝ → ℝ} {a : ℝ} (h : R.MeanLe n f a) : R.cut.MeanLe n f a := by
  obtain ⟨F, h1, h2, h3, h4⟩ := h; exact ⟨F, h1, h2, fun z hz => h3 z hz.1, h4⟩

lemma SemiMean.cut {n : ℕ} {α β : Type} [Fintype α] [Fintype β] {N : R.Ω → ℝ → Matrix α β ℂ} {a : ℝ} (h : R.SemiMean n N a) : R.cut.SemiMean n N a := by
  obtain ⟨F, h1, h2, h3, h4⟩ := h; exact ⟨F, h1, h2, fun z hz => h3 z hz.1, h4⟩

theorem Basic.cut (h : R.Basic) : R.cut.Basic where
  prob := h.prob
  sgn_meas := h.sgn_meas
  sgn_law := h.sgn_law
  t_pos := h.t_pos
  q_bounds := h.q_bounds
  t_lim := h.t_lim
  τ_pos := h.τ_pos
  M_lim := h.M_lim
  T_lim := h.T_lim
  L_big := h.L_big
  reach := h.reach
  S_meas n := (h.S_meas n).inter (measurable_snd measurableSet_Ioo)
  Bad_meas := h.Bad_meas
  Bad_lim := h.Bad_lim
  S_lim := by
    refine h.S_lim.congr fun n => ?_
    congr 1
    have := h.prob
    have h0 : R.Q {z | z.2 ∉ Ioo u v} = 0 := by
      have e : {z : R.Ω × ℝ | z.2 ∉ Ioo u v} = univ ×ˢ (Ioo u v)ᶜ := by ext z; simp
      rw [e, Q, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo.compl]; simp
    refine le_antisymm (measure_mono fun z hz => ⟨hz.1, fun h1 => hz.2 h1.1⟩) ?_
    change R.Q ({z | z.1 ∉ R.Bad n} \ (R.S n ∩ {z | z.2 ∈ Ioo u v})) ≤ _
    refine (measure_mono (t := ({z | z.1 ∉ R.Bad n} \ R.S n) ∪ {z | z.2 ∉ Ioo u v}) fun z hz => ?_).trans ((measure_union_le _ _).trans (by rw [h0, add_zero]))
    by_cases h1 : z.2 ∈ Ioo u v
    · exact Or.inl ⟨hz.1, fun h2 => hz.2 ⟨h2, h1⟩⟩
    · exact Or.inr h1
  D_meas := h.D_meas
  a_meas := h.a_meas
  d_meas := h.d_meas
  g_meas := h.g_meas
  W_meas := h.W_meas
  X_meas := h.X_meas
  U_meas := h.U_meas

theorem Records.cut (h : R.Records c C e) : R.cut.Records c C e where
  supp n j hj z hz := h.supp n j hj z hz.1
  bounds n j hj z hz := h.bounds n j hj z hz.1
  anti n j hj z hz := h.anti n j hj z hz.1
  dense n z hz := h.dense n z hz.1
  symm n j hj z hz := h.symm n j hj z hz.1
  ward n j hj z hz := h.ward n j hj z hz.1
  reset n j hj z hz := h.reset n j hj z hz.1
  p_step n j hj z hz := h.p_step n j hj z hz.1
  K_small n j hj z hz := h.K_small n j hj z hz.1

theorem Energy.cut (h : R.Energy c C θ e) : R.cut.Energy c C θ e where
  broad n j hj z hz := h.broad n j hj z hz.1
  affine n j hj z hz := h.affine n j hj z hz.1

theorem Rows.cut (h : R.Rows e) : R.cut.Rows e where
  main k sh := by
    obtain ⟨C, h0, h1⟩ := h.main k sh
    exact ⟨C, h0, fun n j hj => ⟨(h1 n j hj).1.cut, (h1 n j hj).2.1.cut, (h1 n j hj).2.2.1.cut, (h1 n j hj).2.2.2.1.cut, (h1 n j hj).2.2.2.2.cut⟩⟩
  square k sh hs := by
    obtain ⟨C, h0, h1⟩ := h.square k sh hs
    refine ⟨C, h0, fun n j hj => ?_⟩
    obtain ⟨V, h2, h3⟩ := h1 n j hj
    exact ⟨V, h2, h3.1.cut, h3.2.1.cut, h3.2.2.cut⟩

theorem Prefix.cut (h : R.Prefix δ) : R.cut.Prefix δ where
  ergodic := h.ergodic
  markov := h.markov
  equivar := h.equivar
  conv G := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.conv G) (fun _ => zero_le) fun n => lintegral_mono_set fun _ hz => hz.1
  marks s := (h.marks s).mono fun n hn z hz => hn z hz.1
  tail := h.tail
  cover s := by
    obtain ⟨r, hr⟩ := h.cover s
    exact ⟨r, hr.mono fun n hn z hz => hn z hz.1⟩
  δ_lim := h.δ_lim
  removal s := (h.removal s).mono fun _ hn => hn.cut
  W_approx s := (h.W_approx s).mono fun _ hn => hn.cut
  V_approx s := (h.V_approx s).mono fun _ hn => hn.cut

theorem Endpoint.cut (h : R.Endpoint C pr) : R.cut.Endpoint C pr where
  W_supp n z hz := h.W_supp n z hz.1
  W_im n z hz := h.W_im n z hz.1
  W_le n z hz := h.W_le n z hz.1
  inverse n z hz := h.inverse n z hz.1
  paths n r z hz := h.paths n r z hz.1
  U_small := h.U_small
  pr_lim := h.pr_lim

/-- **All properties persist.** -/
theorem Good.cut (h : R.Good) : R.cut.Good := by
  obtain ⟨c, C, θ, e, δ, pr, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h.exists_consts
  exact ⟨h.basic.cut, c, C, θ, e, δ, pr, a1, a2, a3, a4, a5, a6.cut, a7.cut, a8.cut, a9.cut, a10.cut⟩

end RunData

end

end Anderson3D.Diffu
