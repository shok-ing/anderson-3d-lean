import Anderson3D.PrefixRuleNear
import Anderson3D.VarStepData
import Anderson3D.VarStepBasic

/-!
# Quantities of the stored run are local fields

`d n` are the data of a sequence of stored runs (`VarStep.RuleData`), whose clocks converge, stage by stage, to positive numbers and
whose tori become infinite.  `Φ n` is a bounded local rule of fixed radius, applied to the states after `0..J` stages.

* `localField_stored`: if the means at each fixed root far from the origin converge, `Φ` is a local field.

The convergence of the means is the only hypothesis left on the run.
-/

namespace Anderson3D.PrefixRule

open Set Filter Topology MeasureTheory
open Anderson3D Anderson3D.StageState Anderson3D.GapLoc Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapAProb
  Anderson3D.SweepReset Anderson3D.PrefixTree Anderson3D.VarStep Anderson3D.FullAssemblyRepaired3 AndersonTools

noncomputable section

section Bounded

variable {ι : Type*} {l : Filter ι}

/-- Eventually bounded. -/
def EvB (l : Filter ι) (f : ι → ℕ) : Prop := ∃ K, ∀ᶠ n in l, f n ≤ K

lemma EvB.const (c : ℕ) : EvB l fun _ => c := ⟨c, Eventually.of_forall fun _ => le_rfl⟩

lemma EvB.add {f g : ι → ℕ} (hf : EvB l f) (hg : EvB l g) : EvB l fun n => f n + g n := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨K', hK'⟩ := hg
  exact ⟨K + K', (hK.and hK').mono fun n h => Nat.add_le_add h.1 h.2⟩

lemma EvB.mul {f g : ι → ℕ} (hf : EvB l f) (hg : EvB l g) : EvB l fun n => f n * g n := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨K', hK'⟩ := hg
  exact ⟨K * K', (hK.and hK').mono fun n h => Nat.mul_le_mul h.1 h.2⟩

lemma EvB.sum {J : ℕ} {f : ℕ → ι → ℕ} (hf : ∀ s < J, EvB l (f s)) : EvB l fun n => ∑ s ∈ Finset.range J, f s n := by
  induction J with
  | zero => simpa using EvB.const 0
  | succ J ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun s hs => hf s (hs.trans (Nat.lt_succ_self J))).add (hf J (Nat.lt_succ_self J))

lemma EvB.ceil {f : ι → ℝ} {y : ℝ} (h : Tendsto f l (𝓝 y)) : EvB l fun n => ⌈f n⌉₊ :=
  ⟨⌈y + 1⌉₊, (h.eventually_le_const (lt_add_one y)).mono fun _ hn => Nat.ceil_mono hn⟩

lemma EvB.floor {f : ι → ℝ} {y : ℝ} (h : Tendsto f l (𝓝 y)) : EvB l fun n => ⌊f n⌋₊ :=
  ⟨⌊y + 1⌋₊, (h.eventually_le_const (lt_add_one y)).mono fun _ hn => Nat.floor_mono hn⟩

lemma EvB.clock {t : ι → ℝ} {τ : ℝ} (hτ : 0 < τ) (h : Tendsto t l (𝓝 τ)) (a : ℝ) : EvB l fun n => ⌈t n ^ a⌉₊ :=
  .ceil (h.rpow_const (Or.inl hτ.ne'))

lemma EvB.resetRad {t : ι → ℝ} {τ : ℝ} (hτ : 0 < τ) (h : Tendsto t l (𝓝 τ)) : EvB l fun n => GapLoc.resetRad (t n) :=
  .ceil ((h.inv₀ hτ.ne').pow 4)

lemma EvB.resetDepth {t : ι → ℝ} {τ : ℝ} (hτ : 0 < τ) (h : Tendsto t l (𝓝 τ)) (D : ℝ) : EvB l fun n => GapLoc.resetDepth D (t n) := by
  have h1 : Tendsto (fun n => Real.log (2 / t n)) l (𝓝 (Real.log (2 / τ))) :=
    (tendsto_const_nhds.div h hτ.ne').log (by positivity)
  exact (EvB.ceil (h1.const_mul 8000)).mul (.ceil (h1.const_mul D))

end Bounded

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {ι : Type*} {l : Filter ι}

lemma evB_nearRad {d : ι → RuleData ha hab hb} {D : ℝ} {s : ℕ} {τ τ' : ℝ} (hτ : 0 < τ) (hτ' : 0 < τ')
    (h : Tendsto (fun n => (d n).H.clock s) l (𝓝 τ)) (h' : Tendsto (fun n => (d n).H.clock (s + 1)) l (𝓝 τ')) :
    EvB l fun n => nearRad (d n).I D D s := by
  have hB : ∀ n, (d n).I.B = Freedman.BPar := fun _ => rfl
  have hN : ∀ n, ((d n).p.P ha hab hb).Nc = 4096 := fun _ => rfl
  have hr := ((EvB.resetDepth hτ' h' D).add (.const 1)).mul (EvB.resetRad hτ' h')
  have hc : EvB l fun n => cascR (d n).H s Freedman.BPar := (EvB.const _).mul (.clock hτ h _)
  have hs : EvB l fun n => side (d n).H s := .clock hτ h _
  have h5 : EvB l fun n => buf5 (d n).H s := .clock hτ h _
  have ht : EvB l fun n => testR (d n).H s Freedman.BPar := hc.add h5
  have hx : EvB l fun n => boxR (d n).H s Freedman.BPar := by
    exact ht.add (((EvB.const 10).mul hc).add ((EvB.const 2).mul hs))
  unfold nearRad
  simp only [hB, hN]
  exact ((((EvB.const 4096).mul (ht.add (((EvB.const 2).mul hs).add hx))).add hr).add
    ((EvB.const 2).mul (.floor (h'.rpow_const (Or.inl hτ'.ne'))))).add hr

lemma run_eq_stRun (d : RuleData ha hab hb) {D : ℝ} (hD : d.p.D = D) (w : d.Om) (j : ℕ) :
    d.run (d.p.P ha hab hb).u (d.p.P ha hab hb).v w j =
      stRun d.I (aPass3 d.p.Cin) d.p.B0 d.p.C₅ (d.p.q * crB a b) D D d.S0 j w := by subst hD; rfl

/-- **A bounded local rule applied to the stored run is a local field**, if its means at fixed roots converge. -/
theorem localField_stored {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {d : ι → RuleData ha hab hb} {D : ℝ}
    (hD : ∀ n, (d n).p.D = D) {pr : ∀ n, Ω → (d n).Om}
    (hpm : ∀ n, ∀ h : (d n).Om → ℝ, Measurable fun ω => h (pr n ω))
    (hpr : ∀ n, ∀ h : (d n).Om → ℝ, ∫ ω, h (pr n ω) ∂Pr = ∑ w, (sampleLaw (d n).I).prob w * h w)
    (hL : Tendsto (fun n => (d n).H.L) l atTop) (hm : Tendsto (fun n => (d n).H.m) l atTop) {τ : ℕ → ℝ} (hτ : ∀ s, 0 < τ s)
    (hclk : ∀ s, Tendsto (fun n => (d n).H.clock s) l (𝓝 (τ s))) {J : ℕ} (hJ : 0 < J)
    (hτ0 : ∀ s < J, ∀ᶠ n in l, (d n).H.clock s ≤ schedTstar Freedman.BPar) {sd : ℕ → ℕ} (hsd : ∀ s < J, 0 < sd s)
    (hside : ∀ s < J, ∀ᶠ n in l, side (d n).H s = sd s) {r : ℕ} {Φ : ∀ n, (ℕ → PairSt (d n).H) → Torus3D (d n).H.L → ℝ}
    (hΦ : ∀ᶠ n in l, LocalRule J r (Φ n)) {M : ℝ} (hM : ∀ n p x, |Φ n p x| ≤ M) {T₀ : ℕ}
    (hlim : ∀ t : Fin 3 → ℤ, (∀ i, (T₀ : ℤ) ≤ t i) → ∃ y, Tendsto (fun n => ∑ w, (sampleLaw (d n).I).prob w *
      Φ n (fun j => (d n).run ((d n).p.P ha hab hb).u ((d n).p.P ha hab hb).v w j) (Operator.projTorus (d n).H.L t)) l (𝓝 y)) :
    ∃ c, LocalField l Pr (fun n => (d n).H.L)
      (fun n ω x => Φ n (fun j => (d n).run ((d n).p.P ha hab hb).u ((d n).p.P ha hab hb).v (pr n ω) j) x) M c := by
  obtain ⟨N, hN⟩ := EvB.sum (J := J) (f := fun s n => nearRad (d n).I D D s) fun s _ =>
    evB_nearRad (hτ s) (hτ (s + 1)) (hclk s) (hclk (s + 1))
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ s ∈ Finset.range J, sd s := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ s ∈ Finset.range J, 8 * sd s := ⟨_, rfl⟩
  have hsB : ∀ s < J, sd s ≤ B := fun s hs => hB ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hs)
  have hsp : ∀ s < J, 8 * sd s ∣ p := fun s hs => hp ▸ Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hs)
  have hp0 : 0 < p := hp ▸ Finset.prod_pos fun s hs => by have := hsd s (Finset.mem_range.1 hs); omega
  obtain ⟨K, hK⟩ : ∃ K, K = r + N + 9 * B + T₀ := ⟨_, rfl⟩
  have hside' : ∀ᶠ n in l, ∀ s < J, side (d n).H s = sd s := by
    have := (Finset.eventually_all (Finset.range J)).2 fun s hs => hside s (Finset.mem_range.1 hs)
    exact this.mono fun n h s hs => h s (Finset.mem_range.2 hs)
  have hclk' : ∀ᶠ n in l, ∀ s < J, (d n).H.clock s ≤ schedTstar Freedman.BPar := by
    have := (Finset.eventually_all (Finset.range J)).2 fun s hs => hτ0 s (Finset.mem_range.1 hs)
    exact this.mono fun n h s hs => h s (Finset.mem_range.2 hs)
  have hbig : ∀ᶠ n in l, ∀ s < J, 6 * (d n).H.clock (s + 1) ^ (-10 : ℝ) < (d n).H.L := by
    have := (Finset.eventually_all (Finset.range J)).2 fun s _ => by
      have h1 : Tendsto (fun n => 6 * (d n).H.clock (s + 1) ^ (-10 : ℝ)) l (𝓝 (6 * τ (s + 1) ^ (-10 : ℝ))) :=
        ((hclk (s + 1)).rpow_const (Or.inl (hτ (s + 1)).ne')).const_mul 6
      exact (h1.eventually_lt_const (lt_add_one _)).and
        ((tendsto_natCast_atTop_atTop (R := ℝ).comp hL).eventually_ge_atTop (6 * τ (s + 1) ^ (-10 : ℝ) + 1))
    exact this.mono fun n h s hs => (h s (Finset.mem_range.2 hs)).1.trans_le (h s (Finset.mem_range.2 hs)).2
  have hrun := fun n w j => run_eq_stRun (d n) (hD n) w j
  simp only [hrun] at hlim ⊢
  have hT : ∀ (o : Fin 3 → ZMod p) i, (T₀ : ℤ) ≤ repr0 p (K + 9 * B) o i := fun o i => by unfold repr0; push_cast; omega
  choose! y hy using hlim
  refine ⟨_, localField_of_run (B := B) (K := K) (N := r + N) hpm hpr hL hp0 hJ (fun s hs => ⟨hsd s hs, hsB s hs, hsp s hs⟩) hside'
    (g := fun n w x => Φ n (fun j => stRun (d n).I (aPass3 (d n).p.Cin) (d n).p.B0 (d n).p.C₅
      ((d n).p.q * crB a b) D D (d n).S0 j w) x) (fun n w x => hM n _ x) ?_ ?_ fun o => hy _ (hT o)⟩
  · filter_upwards [hN, hclk', hΦ, hm.eventually_ge_atTop J] with n h1 h2 h3 h4 x
    exact readsNear_run h4 h2 h3 (Nat.add_le_add_left h1 r) x
  · filter_upwards [hN, hclk', hΦ, hm.eventually_ge_atTop J, hside', hbig, hL.eventually_gt_atTop (18 * B)] with n h1 h2 h3 h4 h5 h6 h7
    intro t t' hd ht ht' w w' hw
    have hLA : ∀ s : Fin (d n).H.m, s.val < J → LargeAt (d n).H s := fun s hs => by
      have h8 := h5 s.val hs
      have h9 := hsB s.val hs
      have h10 := h6 s.val hs
      constructor
      · omega
      · exact h10
    have hw' := hw.mono (N := r + N) (J := J) (by omega) le_rfl
    have ho : ∀ s < J, (d n).I.o s = 0 := fun _ _ => rfl
    have hsum := (Nat.add_le_add_left h1 r)
    refine hcov_run (N := r + N) (t := t) (t' := t') h4 ho rfl hLA h2 (fun s hs i => ?_) (fun s hs z hz i => ?_) h3 hsum hw'
    · rw [h5 s hs]
      exact (Int.natCast_dvd_natCast.2 (hsp s hs)).trans (hd i)
    · have h8 := h5 s hs
      have h9 := hsB s hs
      have h10 := hsd s hs
      have h11 : (0 - z i).natAbs ≤ r + N := dZ_le.1 hz i
      have h12 := ht i
      have h13 := ht' i
      rw [h8]
      constructor <;> refine regAx_of_lt h10 ?_ ?_ <;> omega

end

end Anderson3D.PrefixRule
