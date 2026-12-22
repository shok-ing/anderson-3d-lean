import Anderson3D.PrefixStageRun
import Anderson3D.PrefixRuleField

/-!
# From the layers to the limit law

* `limL`, `limC`, `approach` : the filters of all approaches to `qs`, one for each factor which occurs.
* `patU` : the pattern which a coupled input `U` shows in a window; `match_pat` : the coupled sample and the sample of the pattern
  agree in the window. There are countably many patterns, so the excluded factors do not depend on `U`.
* `tendsto_marks` : at the sample of a pattern the local environments converge, by the convergence of the stored records and `MarkInput`.
* `localField_locX` : so the functions of the local environments are local fields.
* **`lawAvoid_of_layers`** : the limit law `LawAvoid` from the four statements about the layers and `MarkInput`.
-/

namespace Anderson3D.PrefixStage

open Set Filter Topology MeasureTheory
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.GapA.Sched Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.Multiscale Anderson3D.VarStep
open Anderson3D.PrefixTree Anderson3D.PrefixCommit Anderson3D.PrefixLim Anderson3D.BdryRun Anderson3D.DiffuEx Anderson3D.AugSweep
open Anderson3D.Diffu Anderson3D.PrefixRule
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {D N : ℕ} {β σ t₁ : ℝ}

/-! ## 1. The filters -/

/-- All members with the factor `κ` near the limit point. -/
def limF (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (D N : ℕ) (β σ t₁ qs κ : ℝ) : Filter (Mem ha hab hb D N β σ t₁) :=
  𝓟 {x | x.d.H.κ.val = κ} ⊓ (comap (fun x => x.q) (𝓝 qs) ⊓ (comap (fun x => x.d.H.m) atTop ⊓ comap (fun x => x.d.H.L) atTop))

/-- The factors which occur. -/
def limC (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (D N : ℕ) (β σ t₁ qs : ℝ) : Set ℝ :=
  {κ | κ ∈ Ioo (15 / 16 : ℝ) 1 ∧ NeBot (limF ha hab hb D N β σ t₁ qs κ)}

open Classical in
/-- The same filters, made nontrivial at factors which do not occur. -/
def limL (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (D N : ℕ) (β σ t₁ qs κ : ℝ) : Filter (Mem ha hab hb D N β σ t₁) :=
  if NeBot (limF ha hab hb D N β σ t₁ qs κ) then limF ha hab hb D N β σ t₁ qs κ else ⊤

lemma limL_neBot [Nonempty (Mem ha hab hb D N β σ t₁)] (qs κ : ℝ) : NeBot (limL ha hab hb D N β σ t₁ qs κ) := by
  unfold limL
  split_ifs with h
  · exact h
  · infer_instance

lemma limL_eq {qs κ : ℝ} (h : κ ∈ limC ha hab hb D N β σ t₁ qs) :
    limL ha hab hb D N β σ t₁ qs κ = limF ha hab hb D N β σ t₁ qs κ := ite_eq_left h.2

theorem approach {qs : ℝ} (h1 : 3 / 4 < qs) (h2 : qs < β) (h3 : β < 1) (h4 : 0 < σ) (h5 : σ < 1) (h6 : SizesOK a b σ D qs) :
    Approach (limL ha hab hb D N β σ t₁ qs) (limC ha hab hb D N β σ t₁ qs) qs where
  sub := fun _ h => h.1
  kap := fun κ hκ => by
    rw [limL_eq hκ]
    exact mem_inf_of_left (mem_principal_self _)
  q := fun κ hκ => by
    rw [limL_eq hκ]
    exact tendsto_comap.mono_left (inf_le_right.trans inf_le_left)
  m := fun κ hκ => by
    rw [limL_eq hκ]
    exact tendsto_comap.mono_left (inf_le_right.trans (inf_le_right.trans inf_le_left))
  L := fun κ hκ => by
    rw [limL_eq hκ]
    exact tendsto_comap.mono_left (inf_le_right.trans (inf_le_right.trans inf_le_right))
  qs_lo := h1
  qs_lt := h2
  β_lt := h3
  σ_pos := h4
  σ_lt := h5
  sizes := h6

section Seq

variable {qs : ℝ} {kf : Factor} {M : Set ℝ} (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M)

/-- **A sequence is an approach with its factor.** -/
theorem tendsto_mem : Tendsto (mem S) atTop (limF ha hab hb D N β σ t₁ qs kf.val) :=
  tendsto_inf.2 ⟨tendsto_principal.2 (.of_forall fun n => by
    change (S.z n).H.κ.val = kf.val; rw [S.kappa n]),
    tendsto_inf.2 ⟨tendsto_comap_iff.2 S.q_lim, tendsto_inf.2 ⟨tendsto_comap_iff.2 S.m_lim, tendsto_comap_iff.2 S.L_lim⟩⟩⟩

include S in
lemma mem_limC (hk : kf.val ∈ Ioo (15 / 16 : ℝ) 1) : kf.val ∈ limC ha hab hb D N β σ t₁ qs := ⟨hk, (tendsto_mem S).neBot⟩

lemma tendsto_memL (hk : kf.val ∈ Ioo (15 / 16 : ℝ) 1) : Tendsto (mem S) atTop (limL ha hab hb D N β σ t₁ qs kf.val) := by
  rw [limL_eq (mem_limC S hk)]; exact tendsto_mem S

end Seq

/-! ## 2. The pattern of a coupled input -/

/-- Positions of the window. -/
def win (N : ℕ) : Finset (Fin 3 → ℤ) := (finite_dZ 0 N).toFinset

lemma mem_win {N : ℕ} {z : Fin 3 → ℤ} : z ∈ win N ↔ dZ 0 z ≤ N := (finite_dZ 0 N).mem_toFinset

/-- The flips of the limit in the window. -/
def flipsAt (N : ℕ) (qs : ℝ) (U : UIdx ⊕ ℕ → ℝ) : Set ((Fin 3 → ℤ) × ℕ) :=
  {i | dZ 0 i.1 ≤ N ∧ U (.inl (.inr (.inl i))) < Replay.flipProb qs (i.2 + 1)}

/-- Value of a seed. -/
def seedU (b : ℕ → ℕ) (t : Fin 3 → ℤ) (U : UIdx ⊕ ℕ → ℝ) (c : ℕ × (Fin 3 → ℤ) × ℕ) : ℕ :=
  min ⌊U (.inl (.inr (.inr (c.1, c.2.1 - t, c.2.2)))) * ((2 * (b c.1 ^ 3 - c.2.2) : ℕ) : ℝ)⌋₊ (2 * (b c.1 ^ 3 - c.2.2) - 1)

/-- Indices of the seeds of the window. -/
def seedIx (t : Fin 3 → ℤ) (N J : ℕ) (b : ℕ → ℕ) : Finset (ℕ × (Fin 3 → ℤ) × ℕ) := open Classical in
  Finset.range J ×ˢ ((win N).image (· + t) ×ˢ Finset.range (∑ s ∈ Finset.range J, b s ^ 3))

open Classical in
/-- **The pattern of `U`** in the window about the root `t`. -/
def patU (t : Fin 3 → ℤ) (N J : ℕ) (b : ℕ → ℕ) (qs : ℝ) (U : UIdx ⊕ ℕ → ℝ) : Pat :=
  (((win N).filter fun z => U (.inl (.inl z)) < 1 / 2).image (· + t),
    if h : (flipsAt N qs U).Finite then h.toFinset.image fun i => (i.1 + t, i.2) else ∅,
    Finsupp.onFinset (seedIx t N J b) (fun c => if c ∈ seedIx t N J b then seedU b t U c else 0)
      fun c hc => by by_contra h; exact hc (ite_eq_right h))

lemma chart_shift {L : ℕ} (t z : Fin 3 → ℤ) : coordChart (0 : Torus3D L) t z = coordChart 0 0 (z + t) := by
  funext i
  simp [coordChart]

/-- **The coupled sample and the sample of its pattern agree in the window.** -/
theorem match_pat {x : Mem ha hab hb D N β σ t₁} {ω : x.d.Om} {t : Fin 3 → ℤ} {N' J : ℕ} {b' : ℕ → ℕ} {qs : ℝ} {U : UIdx ⊕ ℕ → ℝ}
    (hw : WindowRule x.d.I t 0 N' J b' U ω) (hJ : 0 < J) (hb' : ∀ s < J, 0 < b' s ∧ side x.d.H s = b' s)
    (hf : (flipsAt N' qs U).Finite) (hfe : ∀ z, dZ 0 z ≤ N' → ∀ k, (U (.inl (.inr (.inl (z, k)))) < Replay.flipProb x.q (k + 1) ↔
      U (.inl (.inr (.inl (z, k)))) < Replay.flipProb qs (k + 1)))
    (hreg : ∀ s < J, ∀ z, dZ 0 z ≤ N' → ∀ i, RegAx x.d.H.L (side x.d.H s) (z i + t i)) :
    SampleMatch x.d.I x.d.I t t 0 N' J ω (smp (patU t N' J b' qs U) x) := by
  classical
  have hpos : ∀ z, dZ 0 z ≤ N' → posOf (coordChart (0 : Torus3D x.d.H.L) t z) = z + t := fun z hz => by
    rw [chart_shift]
    exact posOf_chart fun i => ⟨(hreg 0 hJ z hz i).1, (hreg 0 hJ z hz i).lt⟩
  have hadd : ∀ {z z' : Fin 3 → ℤ}, z + t = z' + t → z = z' := fun h => add_right_cancel h
  refine ⟨fun z hz => ?_, fun z hz n n' hn => ?_, fun w hz s s' hs hsJ hc j j' hj => ?_⟩
  · refine (hw.sign z hz).trans ?_
    change _ = decide (posOf (coordChart (0 : Torus3D x.d.H.L) t z) ∈ (patU t N' J b' qs U).1)
    rw [hpos z hz]
    refine decide_eq_decide.2 ⟨fun h => Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨mem_win.2 hz, h⟩, rfl⟩, fun h => ?_⟩
    obtain ⟨z', h1, h2⟩ := Finset.mem_image.1 h
    rw [← hadd h2]; exact (Finset.mem_filter.1 h1).2
  · obtain rfl : n = n' := Fin.ext hn
    refine (hw.flip z hz n).trans ?_
    change _ = decide ((posOf (coordChart (0 : Torus3D x.d.H.L) t z), n.val) ∈ (patU t N' J b' qs U).2.1)
    rw [hpos z hz]
    refine decide_eq_decide.2 ((hfe z hz n.val).trans ?_)
    unfold patU
    dsimp only
    rw [dite_eq_left hf]
    refine ⟨fun h => Finset.mem_image.2 ⟨(z, n.val), hf.mem_toFinset.2 ⟨hz, h⟩, rfl⟩, fun h => ?_⟩
    obtain ⟨⟨z', k⟩, h1, h2⟩ := Finset.mem_image.1 h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    have h5 := (hf.mem_toFinset.1 h1).2
    dsimp only at h3 h4 h5
    rw [← hadd h3, ← h4]; exact h5
  · obtain rfl : s = s' := Fin.ext hs
    obtain rfl : j = j' := Fin.ext hj
    obtain ⟨hb0, hbs⟩ := hb' s.val hsJ
    refine (hw.seed w hz s hsJ (by rw [← hbs]; exact hc) j).trans ?_
    have hreg' : ∀ i, RegAx x.d.H.L (side x.d.H s) (w i + t i) := hreg s.val hsJ w hz
    have hn : (x.d.I.cfg s ((x.d.I.grid s).tileOf (coordChart (x.d.I.o s) t w)) false).numSlots = b' s.val ^ 3 := by
      rw [numSlots_regular x.d.I s (by rw [hbs]; exact hb0) hreg' hc, hbs]
    have hcp : cornerPos (x.d.I.grid s) ((x.d.I.grid s).tileOf (coordChart (x.d.I.o s) t w)) = w + t := by
      have h1 : coordChart (x.d.I.o s) t w = coordChart (x.d.I.grid s).o 0 (w + t) := chart_shift t w
      rw [h1]
      refine cornerPos_eq (G := x.d.I.grid s) (fun i => ?_) fun i => ?_
      · rw [Pi.zero_apply, add_zero]; exact hreg' i
      · rw [Pi.zero_apply, add_zero]; exact hc i
    have hj3 : j.val < b' s.val ^ 3 := hn ▸ j.2
    have hmem : ((s.val, w + t, j.val) : ℕ × (Fin 3 → ℤ) × ℕ) ∈ seedIx t N' J b' := by
      refine Finset.mem_product.2 ⟨Finset.mem_range.2 hsJ, Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ (mem_win.2 hz),
        Finset.mem_range.2 (hj3.trans_le ?_)⟩⟩
      exact Finset.single_le_sum (f := fun s => b' s ^ 3) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hsJ)
    change _ = min ((patU t N' J b' qs U).2.2 (s.val, cornerPos (x.d.I.grid s) ((x.d.I.grid s).tileOf (coordChart (x.d.I.o s) t w)), j.val))
      (2 * ((x.d.I.cfg s ((x.d.I.grid s).tileOf (coordChart (x.d.I.o s) t w)) false).numSlots - j.val) - 1)
    have hval : (patU t N' J b' qs U).2.2 (s.val, w + t, j.val) = seedU b' t U (s.val, w + t, j.val) := ite_eq_left hmem
    have hn2 : 2 * ((x.d.I.cfg s ((x.d.I.grid s).tileOf (coordChart (x.d.I.o s) t w)) false).numSlots - j.val) - 1 =
        2 * (b' s.val ^ 3 - j.val) - 1 := congrArg (fun k => 2 * (k - j.val) - 1) hn
    rw [hcp, hn2, hval]
    unfold seedU
    dsimp only
    rw [add_sub_cancel_right, min_assoc, min_self]

/-! ## 3. Convergence at the sample of a pattern -/

lemma continuous_clamp {r : ℝ} (hr : 0 ≤ r) : Continuous (EnvSp.clamp hr) := by
  rcases hr.eq_or_lt with rfl | h0
  · have hs : Subsingleton (Metric.closedBall (0 : ℂ) 0) := by
      rw [Metric.closedBall_zero]; infer_instance
    exact (continuous_const (y := EnvSp.clamp hr 0)).congr fun z => Subsingleton.elim _ _
  · refine continuous_induced_rng.2 ?_
    have h1 : (Subtype.val ∘ EnvSp.clamp hr) = fun z : ℂ => ((r / max r ‖z‖ : ℝ) : ℂ) * z := by
      funext z
      change (if ‖z‖ ≤ r then z else ((r / ‖z‖ : ℝ) : ℂ) * z) = _
      split_ifs with h
      · rw [max_eq_left h, div_self h0.ne', Complex.ofReal_one, one_mul]
      · rw [max_eq_right (not_le.1 h).le]
    rw [h1]
    exact (Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.max continuous_norm)
      fun z => (h0.trans_le (le_max_left _ _)).ne')).mul continuous_id

section Env

variable {qs : ℝ} {kf : Factor} {M : Set ℝ} (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M)

/-- The local environment, as a rule applied to the states after all stages. -/
def ruleEnv (j₀ : ℕ) (bd : ℕ → Site3D → ℝ) (G : C(EnvSp (envC S) bd, ℝ)) (I : Finset (Site3D × ℕ × MarkIx)) (R Q : ℕ → ℕ) (E : ℝ) (n : ℕ)
    (p : ℕ → PairSt (mem S n).d.H) (x : Torus3D (mem S n).d.H.L) : ℝ :=
  G (EnvSp.keep I (locEnv (envC S) bd (fun s => recEnv ((mem S n).d.H.clock (j₀ + s)) E ((p (j₀ + s)).2 E)) R Q x))

lemma ruleEnv_local (j₀ : ℕ) (bd : ℕ → Site3D → ℝ) (G : C(EnvSp (envC S) bd, ℝ)) (I : Finset (Site3D × ℕ × MarkIx)) (R Q : ℕ → ℕ)
    (E : ℝ) (n : ℕ) : LocalRule (j₀ + envStage I + 1) (envReach I R Q) (ruleEnv S j₀ bd G I R Q E n) := by
  intro t t' p p' h
  refine congrArg G (locEnv_chart (H := (mem S n).d.H) (envC S) bd _ E R Q I (p := fun s => (p (j₀ + s)).2 E)
    (p' := fun s => (p' (j₀ + s)).2 E) fun s hs v hv => ?_)
  exact (h (j₀ + s) (by omega) _ _ ⟨v, hv, rfl, rfl⟩).2 E

/-- **Convergence of the local environments.** -/
theorem tendsto_marks (hMk : MarkInput ha hab hb) (hβ : β < 1) {E : ℝ} (hE : ∀ n, E ∈ goodE S n) {j₀ : ℕ} {R Q : ℕ → ℕ}
    (hT : ∀ s, StageTame S (j₀ + s) (R s) (Q s)) {bd : ℕ → Site3D → ℝ} (G : C(EnvSp (envC S) bd, ℝ)) (I : Finset (Site3D × ℕ × MarkIx))
    (w : ∀ n, (S.z n).Om) (t : Fin 3 → ℤ)
    (hrec : ∀ q ∈ I, ∀ v, dZ 0 v ≤ envReach I R Q → RecLim atTop fun n => stRecs S n (w n) (j₀ + q.2.1) E (coordChart 0 0 (v + t))) :
    ∃ y, Tendsto (fun n => ruleEnv S j₀ bd G I R Q E n (fun j => (mem S n).d.run (bandU a b) (bandV a b) (w n) j)
      (Operator.projTorus (mem S n).d.H.L t)) atTop (𝓝 y) := by
  have key : ∀ q : Site3D × ℕ × MarkIx, ∃ y, Tendsto (fun n => EnvSp.keep I (locEnv (envC S) bd (fun s =>
      recEnv ((mem S n).d.H.clock (j₀ + s)) E (stRecs S n (w n) (j₀ + s) E)) R Q (Operator.projTorus (mem S n).d.H.L t)) q)
      atTop (𝓝 y) := by
    intro q
    by_cases hq : q ∈ I
    · have hle : dZ 0 q.1 + markReach (R q.2.1) (Q q.2.1) q.2.2 ≤ envReach I R Q :=
        Finset.le_sup (f := fun q : Site3D × ℕ × MarkIx => dZ 0 q.1 + markReach (R q.2.1) (Q q.2.1) q.2.2) hq
      obtain ⟨y, hy⟩ := hMk S hβ E hE w (j₀ + q.2.1) _ _ (hT q.2.1) (q.1 + t) q.2.2 fun v hv => by
        have h1 : dZ q.1 (v - t) ≤ markReach (R q.2.1) (Q q.2.1) q.2.2 := dZ_le.2 fun i => by
          have h2 := dZ_le.1 hv i
          simp only [Pi.add_apply, Pi.sub_apply] at h2 ⊢
          rwa [show q.1 i - (v i - t i) = q.1 i + t i - v i by ring]
        have h3 := hrec q hq (v - t) ((dZ_triangle le_rfl h1).trans hle)
        rwa [sub_add_cancel] at h3
      refine ⟨_, (((continuous_clamp (markRad_nonneg (envC S) bd q.2.1 q.2.2)).tendsto y).comp hy).congr fun n => ?_⟩
      rw [EnvSp.keep_of hq]
      change EnvSp.clamp _ _ = EnvSp.clamp _ (locMark _ _ _ (Operator.projTorus _ t + Operator.projTorus _ q.1) _)
      rw [← chart_add, chart_shift]
      rfl
    · refine ⟨_, (tendsto_const_nhds (x := EnvSp.keep I (locEnv (envC S) bd (fun s =>
        recEnv ((mem S 0).d.H.clock (j₀ + s)) E (stRecs S 0 (w 0) (j₀ + s) E)) R Q (Operator.projTorus (mem S 0).d.H.L t)) q)).congr
          fun n => ?_⟩
      unfold EnvSp.keep
      rw [ite_eq_right hq, ite_eq_right hq]
  choose y hy using key
  have h1 : Tendsto (fun n => EnvSp.keep I (locEnv (envC S) bd (fun s => recEnv ((mem S n).d.H.clock (j₀ + s)) E
      (stRecs S n (w n) (j₀ + s) E)) R Q (Operator.projTorus (mem S n).d.H.L t))) atTop (𝓝 (show EnvSp (envC S) bd from y)) :=
    tendsto_pi_nhds.2 hy
  exact ⟨_, (G.continuous.tendsto _).comp h1⟩

/-! ## 4. The local fields -/

/-- **The functions of the local environments are local fields.** -/
theorem localField_locX (hMk : MarkInput ha hab hb) (hβ : β < 1) {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ}
    (hA : Approach l C qs) (hk : kf.val ∈ C) (hl : Tendsto (mem S) atTop (l kf.val)) {E : ℝ} (hE : ∀ n, E ∈ goodE S n) {Mp : ℕ → ℕ}
    (hrec : ∀ (ξ : Pat) (s : ℕ), ∀ z ∈ Far (Mp s), RecLim atTop fun n => stRecs S n (smp ξ (mem S n)) s E (coordChart 0 0 z))
    {j₀ : ℕ} (K : Coup S) {R Q : ℕ → ℕ} (hT : ∀ s, StageTame S (j₀ + s) (R s) (Q s)) {bd : ℕ → Site3D → ℝ}
    (G : C(EnvSp (envC S) bd, ℝ)) (I : Finset (Site3D × ℕ × MarkIx)) :
    ∃ B c : ℝ, LocalField atTop K.P (BdryRun.side S) (fun n ω x => G (EnvSp.keep I (locX S j₀ K bd R Q n ω E x))) B c := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (f := G) G.continuous.continuousOn
  have hB : ∀ y, |G y| ≤ B := fun y => hB y (mem_univ _)
  obtain ⟨J, hJ⟩ : ∃ J, J = j₀ + envStage I + 1 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = envReach I R Q := ⟨_, rfl⟩
  have hJ0 : 0 < J := by omega
  have hclk : ∀ s, Tendsto (fun n => (mem S n).d.H.clock s) atTop (𝓝 (σ ^ 2 * qs ^ s)) := fun s => (hA.clock hk s).comp hl
  have hdep : ∀ n, (mem S n).d.p.D = (D : ℝ) := S.depth
  choose sd hsd1 hsd2 using hA.side_ev
  have hside : ∀ s, ∀ᶠ n in atTop, GapA.Sched.side (mem S n).d.H s = sd s := fun s => hl.eventually (hsd2 s _ hk)
  obtain ⟨N₀, hN₀⟩ := EvB.sum (J := J) (f := fun s n => nearRad (mem S n).d.I D D s) fun s _ =>
    evB_nearRad (hA.clock_lim_pos s) (hA.clock_lim_pos (s + 1)) (hclk s) (hclk (s + 1))
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = r + N₀ + ∑ s ∈ Finset.range J, Mp s := ⟨_, rfl⟩
  have hMp : ∀ s < J, Mp s ≤ ∑ s ∈ Finset.range J, Mp s := fun s hs =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hs)
  have hsB : ∀ s < J, sd s ≤ ∑ s ∈ Finset.range J, sd s := fun s hs =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hs)
  obtain ⟨hpm, hpr⟩ := K.local_inputs
  have hsideJ : ∀ᶠ n in atTop, ∀ s < J, GapA.Sched.side (mem S n).d.H s = sd s := by
    have := (Finset.eventually_all (Finset.range J)).2 fun s _ => hside s
    exact this.mono fun n h s hs => h s (Finset.mem_range.2 hs)
  have hbig : ∀ᶠ n in atTop, ∀ s < J, 6 * (mem S n).d.H.clock (s + 1) ^ (-10 : ℝ) < (mem S n).d.H.L := by
    have := (Finset.eventually_all (Finset.range J)).2 fun s _ => by
      have h1 := ((hclk (s + 1)).rpow_const (p := (-10 : ℝ)) (Or.inl (hA.clock_lim_pos (s + 1)).ne')).const_mul 6
      exact (h1.eventually_lt_const (lt_add_one _)).and
        ((tendsto_natCast_atTop_atTop (R := ℝ).comp S.L_lim).eventually_ge_atTop (6 * (σ ^ 2 * qs ^ (s + 1)) ^ (-10 : ℝ) + 1))
    exact this.mono fun n h s hs => (h s (Finset.mem_range.2 hs)).1.trans_le (h s (Finset.mem_range.2 hs)).2
  have hsm : ∀ n s, (mem S n).d.H.clock s ≤ schedTstar Freedman.BPar := fun n s => (mem S n).clock_small s
  refine ⟨B, localField_stored (d := fun n => (mem S n).d) (D := (D : ℝ)) hdep (pr := K.π) hpm hpr S.L_lim S.m_lim
    (τ := fun s => σ ^ 2 * qs ^ s) hA.clock_lim_pos hclk hJ0 (fun s _ => .of_forall fun n => hsm n s) (sd := sd) (fun s _ => hsd1 s)
    (fun s _ => hside s) (r := r) (Φ := ruleEnv S j₀ bd G I R Q E)
    (.of_forall fun n => by rw [hJ, hr]; exact ruleEnv_local S j₀ bd G I R Q E n) (M := B) (fun n p x => hB _) (T₀ := T₀) fun t ht => ?_⟩
  -- the window about the root has no seam
  have hreg : ∀ᶠ n in atTop, ∀ s < J, ∀ z, dZ 0 z ≤ r + N₀ → ∀ i, RegAx (mem S n).d.H.L (GapA.Sched.side (mem S n).d.H s) (z i + t i) := by
    filter_upwards [hsideJ, S.L_lim.eventually_ge_atTop (∑ i, (t i).toNat + (r + N₀) + 9 * ∑ s ∈ Finset.range J, sd s)] with n h1 h2 s hs z hz i
    rw [h1 s hs]
    have h3 : (0 - z i).natAbs ≤ r + N₀ := dZ_le.1 hz i
    have h4 := ht i
    have h5 := hsB s hs
    have h6 : (t i).toNat ≤ ∑ i, (t i).toNat := Finset.single_le_sum (f := fun i => (t i).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h7 : (∑ i, (t i).toNat + (r + N₀) + 9 * ∑ s ∈ Finset.range J, sd s : ℕ) ≤ (mem S n).d.H.L := h2
    refine regAx_of_lt (hsd1 s) ?_ ?_ <;> omega
  obtain ⟨Φ, h1, h2, h3⟩ := exists_coupled_runs (l := atTop) (In := fun n => (mem S n).d.I) (t := fun _ => t) (z₀ := 0) (N := r + N₀) (J := J)
    (b := sd) (hreg.mono fun n h => ⟨hJ0, h⟩) (hsideJ.mono fun n h s hs => ⟨hsd1 s, h s hs⟩)
  have hfl := ae_flips_eventually (l := atTop) (Pn := fun n => (mem S n).d.p.P ha hab hb) hA.qs_mem.1.le hA.qs_mem.2
    ((hA.q _ hk).comp hl) 0 (r + N₀)
  have key : ∀ᵐ U ∂unifLaw (UIdx ⊕ ℕ), ∃ y, Tendsto (fun n => ruleEnv S j₀ bd G I R Q E n
      (fun j => (mem S n).d.run (bandU a b) (bandV a b) (Φ n U) j) (Operator.projTorus (mem S n).d.H.L t)) atTop (𝓝 y) := by
    filter_upwards [hfl] with U hU
    obtain ⟨y, hy⟩ := tendsto_marks S hMk hβ hE hT G I (fun n => smp (patU t (r + N₀) J sd qs U) (mem S n)) t fun q hq v hv => by
      have hs : q.2.1 ≤ envStage I := Finset.le_sup (f := fun q : Site3D × ℕ × MarkIx => q.2.1) hq
      refine hrec _ _ (v + t) fun i => ?_
      have h4 : (0 - v i).natAbs ≤ r := dZ_le.1 (hr ▸ hv) i
      have h5 := ht i
      have h6 := hMp (j₀ + q.2.1) (by omega)
      rw [Pi.add_apply]
      omega
    refine ⟨y, hy.congr' ?_⟩
    filter_upwards [h3, hU.2, hreg, hsideJ, hbig, hN₀, S.m_lim.eventually_ge_atTop J, S.L_lim.eventually_gt_atTop (18 * ∑ s ∈ Finset.range J, sd s)]
      with n g1 g2 g3 g4 g5 g6 g7 g8
    have hm := match_pat (g1 U) hJ0 (fun s hs => ⟨hsd1 s, g4 s hs⟩) hU.1 g2 g3
    have hLA : ∀ s : Fin (mem S n).d.H.m, s.val < J → LargeAt (mem S n).d.H s := fun s hs => by
      have h8 := g4 s.val hs
      have h9 := hsB s.val hs
      have h10 := g5 s.val hs
      have h11 : 18 * ∑ s ∈ Finset.range J, sd s < (mem S n).d.H.L := g8
      constructor
      · omega
      · exact h10
    have hrun := fun w j => run_eq_stRun (mem S n).d (hdep n) w j
    have h12 := hcov_run (N := r + N₀) (t := t) (t' := t) (H := (mem S n).d.H) (I := (mem S n).d.I) (A := aPass3 (mem S n).d.p.Cin)
      (B0 := (mem S n).d.p.B0) (C := (mem S n).d.p.C₅) (c_r := (mem S n).d.p.q * crB a b) (D₁ := (D : ℝ)) (D₂ := (D : ℝ))
      (S0 := (mem S n).d.S0) g7 (fun _ _ => rfl) rfl hLA (fun s _ => hsm n s) (fun s _ i => by rw [sub_self]; exact dvd_zero _)
      (fun s hs z hz i => ⟨g3 s hs z hz i, g3 s hs z hz i⟩)
      (Φ := ruleEnv S j₀ bd G I R Q E n) (by rw [hJ]; exact ruleEnv_local S j₀ bd G I R Q E n) (by rw [← hr]; exact Nat.add_le_add_left g6 r) hm
    refine Eq.trans ?_ (h12.symm.trans ?_)
    · exact congrArg (fun p => ruleEnv S j₀ bd G I R Q E n p _) (funext fun j => hrun _ j)
    · exact congrArg (fun p => ruleEnv S j₀ bd G I R Q E n p _) (funext fun j => (hrun _ j).symm)
  classical
  refine ⟨_, means_tendsto (l := atTop) (In := fun n => (mem S n).d.I) h1 h2
    (g := fun n w => ruleEnv S j₀ bd G I R Q E n (fun j => (mem S n).d.run (bandU a b) (bandV a b) w j) (Operator.projTorus (mem S n).d.H.L t))
    (M := B) (fun n w => hB _) (G := fun U => if h : ∃ y, Tendsto (fun n => ruleEnv S j₀ bd G I R Q E n
      (fun j => (mem S n).d.run (bandU a b) (bandV a b) (Φ n U) j) (Operator.projTorus (mem S n).d.H.L t)) atTop (𝓝 y) then h.choose else 0) ?_⟩
  filter_upwards [key] with U hU
  rw [dite_eq_left hU]
  exact hU.choose_spec

end Env

/-! ## 5. The limit law -/

/-- **The limit law** for sequences whose first clocks are below a threshold which depends on `D` and `N` only. -/
def LawAvoid : Prop :=
  ∀ {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6), Below fun D N β σ t₁ => β < 1 → 0 < σ →
    ∃ Z : Set ℝ, IsMeagre Z ∧ ∃ Ec : Set ℝ, Ec.Countable ∧ ∀ qs, 3 / 4 < qs → qs < β → qs ∉ Z → qs ∉ Ec →
      ∃ T : Set ℝ, T.Countable ∧ ∀ kf : Factor, kf.val ∈ Ioo (15 / 16 : ℝ) 1 → kf.val ∉ T →
        ∃ M : Set ℝ, M.Countable ∧ ∃ J : ℕ,
        ∀ (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M) (j₀ : ℕ), J ≤ j₀ → (∀ n, j₀ ≤ (S.z n).H.m) →
          ∀ bd, RowBound S j₀ bd → ∀ K : Coup S, ∀ᵐ E ∂(volume.restrict (Ioo (bandU a b) (bandV a b))),
            PrefixTree.EnvRun atTop K.P (BdryRun.side S) fun n ω x => (envY S j₀ bd K).X n ω E x

/-- **The limit law from the layers.** -/
theorem lawAvoid_of_layers (hS : ∀ {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6), SweepInput ha hab hb)
    (h1 : ∀ {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6), ResetInput₁ ha hab hb)
    (hC : ∀ {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6), ClearInput ha hab hb)
    (h2 : ∀ {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6), ResetInput₂ ha hab hb)
    (hMk : ∀ {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6), MarkInput ha hab hb) : LawAvoid := by
  intro a b ha hab hb
  obtain ⟨τ, hτ, hLay⟩ := exists_layers (hS ha hab hb) (h1 ha hab hb) (hC ha hab hb) (h2 ha hab hb)
  refine ⟨τ, hτ, fun {D N β σ t₁} ht hβ hσ => ⟨∅, IsMeagre.empty, ?_⟩⟩
  have hL := hLay (β := β) (σ := σ) ht
  by_cases hne : Nonempty (Mem ha hab hb D N β σ t₁)
  swap
  · exact ⟨∅, countable_empty, fun qs _ _ _ _ => ⟨∅, countable_empty, fun kf _ _ => ⟨∅, countable_empty, 0,
      fun S => absurd ⟨mem S 0⟩ hne⟩⟩⟩
  obtain ⟨x₀⟩ := id hne
  have hσ1 := x₀.sigma_lt
  have hD : 0 < D := by
    have h := x₀.c.hD
    rw [x₀.depth] at h
    exact_mod_cast h
  obtain ⟨Ec, hEc, hsz⟩ := exists_sizesOK ha hab hb hD hσ hσ1
  refine ⟨Ec, hEc, fun qs hq1 hq2 _ hq3 => ?_⟩
  have h01 : qs ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hq2.trans hβ⟩
  have hA := approach (ha := ha) (hab := hab) (hb := hb) (N := N) (t₁ := t₁) hq1 hq2 hβ hσ hσ1 (hsz qs h01 hq3)
  have hNe : ∀ κ, NeBot (limL ha hab hb D N β σ t₁ qs κ) := fun κ => limL_neBot qs κ
  obtain ⟨T, hT, Mp, hrec⟩ := exists_T hL hA
  refine ⟨T, hT, fun kf hk hkT => ⟨∅, countable_empty, ?_⟩⟩
  obtain ⟨t₀, ht₀, hloc⟩ := exists_locX ha hab hb
  have hpow : Tendsto (fun j : ℕ => σ ^ 2 * qs ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h01.1.le h01.2).const_mul (σ ^ 2)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hpow.eventually_le_const ht₀)
  refine ⟨J, fun S j₀ hj₀ _ bd hbd K => ?_⟩
  filter_upwards [ae_good S] with E hE
  have hl := tendsto_memL S hk
  refine envY_run_of_loc hE (hloc S hβ j₀ (hJ j₀ hj₀) bd hbd K) fun G I R Q hTm => ?_
  exact localField_locX S (hMk ha hab hb) hβ hA (mem_limC S hk) hl hE
    (fun ξ s z hz => (hrec kf.val (mem_limC S hk) hkT ξ s z hz E (hE 0).1).comp hl) K hTm G I

end

end Anderson3D.PrefixStage
