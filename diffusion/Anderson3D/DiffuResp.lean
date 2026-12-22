import Anderson3D.DiffuDet

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: response of the final kernel to slow plane waves

`response`: along an ultrafilter of runs on which the environments of a fixed (sample, energy) converge to the ergodic
law, `F (ψ b(X))` is close to `ψ p · amp`, with an error controlled by the freezing stage `s` only.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ComplexConjugate Matrix

noncomputable section

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ : ℕ → ℝ}

/-- Marks of the conductances of stage `s`. -/
def cS (R : RunData σ u v) (s : ℕ) : Site3D → C(R.Env, ℝ) := cM (R.τ s) (R.md s) (R.mg s)

/-- Mark of `p` at stage `s`. -/
def pS (R : RunData σ u v) (hc : 0 < c) (s : ℕ) : C(R.Env, ℝ) := pM c hc (R.mA s) (R.md s)

/-- Tail sums of the relative errors. -/
def tl (e : ℕ → ℝ) (s : ℕ) : ℝ := ∑' i, e (i + s)

/-- A truncation of the displacements that is good enough at stage `s`. -/
structure Trunc (R : RunData σ u v) (C θ : ℝ) (s : ℕ) (ε₀ : ℝ) (F : Finset Site3D) : Prop where
  ex : ∃ (r : ℕ) (bt : Site3D → ℝ) (δF : ℝ), 0 ≤ δF ∧
    (∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x, ∃ w : Site3D, siteNorm w ≤ r ∧ x + projTorus (R.L n) w ∈ (R.st n s z.1 z.2).D) ∧
    (∀ w y, ‖R.mg s w y‖ ^ 2 ≤ bt w) ∧ (∀ G : Finset Site3D, Disjoint G F → ∑ w ∈ G, siteNorm w ^ 2 * bt w ≤ δF) ∧
    R.τ s * C ^ 2 * δF * Kext r (2 * θ * R.τ s) C ≤ ε₀

lemma exists_trunc (hB : R.Basic) (hP : R.Prefix δ) (hθ : 0 < θ) (hC : 0 < C) (s : ℕ) {ε₀ : ℝ} (hε : 0 < ε₀) :
    ∃ F, R.Trunc C θ s ε₀ F := by
  obtain ⟨r, hr⟩ := hP.cover s
  obtain ⟨bt, h1, h2⟩ := hP.tail s
  have hτ := hB.τ_pos s
  set K := R.τ s * C ^ 2 * Kext r (2 * θ * R.τ s) C with hK
  have hK0 : 0 ≤ K := mul_nonneg (by positivity) (Kext_nonneg r (by positivity) hC)
  set δF := ε₀ / (K + 1) with hδ
  have hδ0 : 0 < δF := by positivity
  obtain ⟨F, hF⟩ := summable_iff_vanishing.1 h1 (Metric.ball 0 δF) (Metric.ball_mem_nhds _ hδ0)
  refine ⟨F, ⟨r, bt, δF, hδ0.le, hr, h2, fun G hG => ?_, ?_⟩⟩
  · by_cases hne : Nonempty R.Env
    · obtain ⟨y⟩ := hne
      have hb : ∀ w, 0 ≤ bt w := fun w => (sq_nonneg _).trans (h2 w y)
      have h3 := hF G hG
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at h3
      refine le_trans (Finset.sum_le_sum fun w _ => ?_) ((le_abs_self _).trans h3.le)
      nlinarith [hb w]
    · exfalso
      exact hne ⟨R.X 0 (Classical.choice (have := hB.prob; nonempty_of_isProbabilityMeasure R.P)) 0 0⟩
  · calc _ = K * δF := by rw [hK]; ring
      _ ≤ (K + 1) * δF := by nlinarith
      _ = ε₀ := by rw [hδ]; field_simp

section

variable (hB : R.Basic) (hR : R.Records c C e) (hE : R.Energy c C θ e) (hP : R.Prefix δ) (hc : 0 < c) (hθ : 0 < θ)
  (he : ∀ j, 0 ≤ e j) (he1 : ∀ j, e j ≤ 1 / 4) (hsum : Summable e)

include hR in
lemma st_symm {n j : ℕ} (hj : j ≤ R.M n) {z : R.Ω × ℝ} (hz : z ∈ R.S n) : (R.st n j z.1 z.2).gᵀ = (R.st n j z.1 z.2).g :=
  hR.symm n j hj z hz

include hR hc in
lemma C_pos {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) : 0 < C ∧ (R.fin n z.1 z.2).D.Nonempty := by
  have h1 := hR.dense n z hz
  have hN : (0 : ℝ) < (R.L n : ℝ) ^ 3 := by have := NeZero.pos (R.L n); positivity
  have h2 : 0 < (R.fin n z.1 z.2).D.card := by exact_mod_cast lt_of_lt_of_le (mul_pos hc hN) h1
  obtain ⟨x, hx⟩ := Finset.card_pos.1 h2
  obtain ⟨h3, h4, -, -⟩ := hR.bounds n (R.M n) le_rfl z hz x hx
  exact ⟨hc.trans_le (h3.trans h4), ⟨x, hx⟩⟩

include hR hc in
lemma st_d_nonneg {n j : ℕ} (hj : j ≤ R.M n) {z : R.Ω × ℝ} (hz : z ∈ R.S n) (x : Torus3D (R.L n)) : 0 ≤ (R.st n j z.1 z.2).d x := by
  by_cases hx : x ∈ (R.st n j z.1 z.2).D
  · exact hc.le.trans (hR.bounds n j hj z hz x hx).2.2.1
  · rw [(hR.supp n j hj z hz x hx).2.1]

include hB hE hc hθ in
lemma inv_low {n j : ℕ} (hj : j ≤ R.M n) {z : R.Ω × ℝ} (hz : z ∈ R.S n) {f : Torus3D (R.L n) → ℂ}
    (hf : (R.st n j z.1 z.2).Neutral f) : c * Traces.vecNormSq f ≤ (R.st n j z.1 z.2).inv (R.t n j) f := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) (hE.broad n j hj z hz f hf).1
  have := mul_nonneg (mul_nonneg hθ.le (hB.t_pos n j).le) (invLap_nn f)
  linarith

include hB hR hE hc hθ in
lemma inv_bdd {n j : ℕ} (hj : j ≤ R.M n) {z : R.Ω × ℝ} (hz : z ∈ R.S n) {f : Torus3D (R.L n) → ℂ}
    (hf : (R.st n j z.1 z.2).Neutral f) : DBdd ((R.st n j z.1 z.2).dir (R.t n j)) f := by
  by_cases h0 : f = 0
  · rw [h0]
    refine dbdd_zero fun g => ?_
    rw [dir_eq]
    exact gE_nonneg (dw_nonneg (hB.t_pos n j).le (st_d_nonneg hR hc hj hz)) g
  · refine dbdd_of_pos (lt_of_lt_of_le (mul_pos hc ?_) (inv_low hB hE hc hθ hj hz hf))
    refine lt_of_le_of_ne (by unfold Traces.vecNormSq; positivity) fun h => h0 ?_
    funext x
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h.symm x (Finset.mem_univ x)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

include hB hR hE hc hθ he he1 in
lemma fin_rec {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) : FinRec (R.fin n z.1 z.2) (R.T n) c C (e (R.M n)) c where
  c0 := hc
  C0 := (C_pos hR hc hz).1
  cl0 := hc
  T0 := hB.t_pos n _
  e0 := he _
  e1 := (he1 _).trans (by norm_num)
  supp x hx := ⟨(hR.supp n _ le_rfl z hz x hx).1, (hR.supp n _ le_rfl z hz x hx).2.1⟩
  bounds := hR.bounds n _ le_rfl z hz
  symm := hR.symm n _ le_rfl z hz
  ward x := by
    have h1 := congrFun (congrFun (hR.ward n _ le_rfl z hz) x) x
    rw [Matrix.smul_apply, Matrix.mul_apply] at h1
    have h2 : (Traces.matIm (R.st n (R.M n) z.1 z.2).g x x).re = ((R.fin n z.1 z.2).g x x).im := by
      rw [Traces.matIm, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul]
      change _ = ((R.st n (R.M n) z.1 z.2).g x x).im
      generalize (R.st n (R.M n) z.1 z.2).g x x = w
      have : w - star w = 2 * Complex.I * (w.im : ℂ) := by
        apply Complex.ext
        · simp
        · simp; ring
      rw [this, ← mul_assoc, inv_mul_cancel₀ (by simp), one_mul, Complex.ofReal_re]
    rw [← h2, h1, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, mul_right_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    rfl
  reset x := hR.reset n _ le_rfl z hz x
  bdd f hf := inv_bdd hB hR hE hc hθ le_rfl hz hf
  low f hf := inv_low hB hE hc hθ le_rfl hz hf

include hR hc in
lemma p_mem {n j : ℕ} (hj : j ≤ R.M n) {z : R.Ω × ℝ} (hz : z ∈ R.S n) (x : Torus3D (R.L n)) :
    0 ≤ (R.st n j z.1 z.2).p x ∧ (R.st n j z.1 z.2).p x ≤ C / c := by
  have hC := (C_pos hR hc hz).1
  by_cases hx : x ∈ (R.st n j z.1 z.2).D
  · obtain ⟨h1, h2, h3, h4⟩ := hR.bounds n j hj z hz x hx
    exact ⟨div_nonneg (hc.le.trans h3) (hc.le.trans h1), div_le_div₀ hC.le h4 hc h1⟩
  · rw [StageRec.p, (hR.supp n j hj z hz x hx).2.1, zero_div]; exact ⟨le_rfl, by positivity⟩

include hR hc he hsum in
/-- Change of the coordinate `p` after stage `s`. -/
lemma p_change {n s : ℕ} (hs : s ≤ R.M n) {z : R.Ω × ℝ} (hz : z ∈ R.S n) (x : Torus3D (R.L n)) :
    |(R.st n s z.1 z.2).p x - (R.fin n z.1 z.2).p x| ≤ C / c * (tl e s +
      if x ∈ (R.st n s z.1 z.2).D ∧ x ∉ (R.fin n z.1 z.2).D then 1 else 0) := by
  have hC := (C_pos hR hc hz).1
  have htl : 0 ≤ tl e s := tsum_nonneg fun i => he _
  by_cases hx : x ∈ (R.fin n z.1 z.2).D
  · have key : ∀ j, s ≤ j → j ≤ R.M n → |(R.st n s z.1 z.2).p x - (R.st n j z.1 z.2).p x| ≤ C / c * ∑ i ∈ Finset.Ico s j, e i := by
      intro j hsj
      induction j, hsj using Nat.le_induction with
      | base => intro _; simp
      | succ j hsj ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := hR.p_step n j (by omega) z hz x (D_anti hR hj le_rfl hz hx)
        have h3 := (p_mem hR hc (show j ≤ R.M n by omega) hz x).2
        rw [Finset.sum_Ico_succ_top hsj, mul_add]
        have h4 : e j * (R.st n j z.1 z.2).p x ≤ C / c * e j := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h3 (he j)
        have h5 := abs_sub_le ((R.st n s z.1 z.2).p x) ((R.st n j z.1 z.2).p x) ((R.st n (j + 1) z.1 z.2).p x)
        rw [abs_sub_comm ((R.st n j z.1 z.2).p x)] at h5
        linarith
    refine (key _ hs le_rfl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hsum' : ∑ i ∈ Finset.Ico s (R.M n), e i ≤ tl e s := by
      rw [Finset.sum_Ico_eq_sum_range, tl]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [add_comm]))
        (((summable_nat_add_iff s).2 hsum).sum_le_tsum (Finset.range (R.M n - s)) fun i _ => he _)
    refine hsum'.trans (le_add_of_nonneg_right ?_)
    positivity
  · have h0 : (R.fin n z.1 z.2).p x = 0 := by
      rw [StageRec.p, RunData.fin, (hR.supp n _ le_rfl z hz x hx).2.1, zero_div]
    rw [h0, sub_zero]
    by_cases hx' : x ∈ (R.st n s z.1 z.2).D
    · rw [ite_eq_left ⟨hx', hx⟩, abs_of_nonneg (p_mem hR hc hs hz x).1]
      refine (p_mem hR hc hs hz x).2.trans ?_
      have : 0 ≤ C / c * tl e s := by positivity
      linarith
    · rw [StageRec.p, (hR.supp n s hs z hz x hx').2.1, zero_div, abs_zero]
      positivity

include hR hP in
lemma mark_rec {s : ℕ} (n : ℕ) (hs : s ≤ R.M n) {z : R.Ω × ℝ} (hz : z ∈ R.S n)
    (hm : ∀ x, R.mD s (R.X n z.1 z.2 x) = (if x ∈ (R.st n s z.1 z.2).D then 1 else 0) ∧
      R.mA s (R.X n z.1 z.2 x) = (R.st n s z.1 z.2).a x ∧ R.md s (R.X n z.1 z.2 x) = (R.st n s z.1 z.2).d x ∧
      ∀ w, R.mg s w (R.X n z.1 z.2 x) = if Canon (R.L n) w then (R.st n s z.1 z.2).g x (x + projTorus (R.L n) w) else 0) :
    MarkRec (R.st n s z.1 z.2) (R.X n z.1 z.2) (R.mD s) (R.mA s) (R.md s) (R.mg s) c C where
  equivar := hP.equivar n z.1 z.2
  D x := (hm x).1
  A x := (hm x).2.1
  d x := (hm x).2.2.1
  g x := (hm x).2.2.2
  supp x hx := ⟨(hR.supp n s hs z hz x hx).1, (hR.supp n s hs z hz x hx).2.1⟩
  bounds := hR.bounds n s hs z hz

omit hB hR hE hP hc hθ he he1 hsum in
lemma resp_fin {Km Kf B t ρ ε a e' : ℝ} (hKm : 0 ≤ Km) (hKf : 0 ≤ Kf) (ht : 0 ≤ t) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (ha : a ≤ ε) (he' : e' ≤ ε) :
    2 * (Kf * (8 * t + a + e' + (4 * ε * B ^ 2 + 3 * (ε + Km * (t + ρ))))) + 2 * ε ≤
      (2 * (Kf * (13 + 4 * B ^ 2 + 3 * Km)) + 2) * (t + ρ + ε) := by
  have h11 : 8 * t + a + e' + (4 * ε * B ^ 2 + 3 * (ε + Km * (t + ρ))) ≤ (13 + 4 * B ^ 2 + 3 * Km) * (t + ρ + ε) := by
    have a1 : 0 ≤ B ^ 2 * (t + ρ) := by positivity
    have a2 : 0 ≤ Km * ε := by positivity
    linarith
  have h12 := mul_le_mul_of_nonneg_left h11 hKf
  linarith

/-- Bound of the amplitude. -/
def A0 (c C B : ℝ) : ℝ := C / c * B / ((c / C) ^ 2 * c)

/-- Constant of `response`. -/
def Kr (c C B : ℝ) : ℝ :=
  2 * (Kfin c C c B * (13 + 4 * B ^ 2 + 3 * Kmass (C / c) (A0 c C B + 1 + 2 * (B / (c / C))) B)) + 2

omit hB hR hE hP hθ he he1 hsum in
lemma Kmass_nonneg {P Rv B : ℝ} (hP : 0 ≤ P) (hRv : 0 ≤ Rv) (hB : 0 ≤ B) : 0 ≤ Kmass P Rv B := by unfold Kmass; positivity

variable {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {z : R.Ω × ℝ} (hzS : ∀ᶠ n in 𝒰, z ∈ R.S n)

include hR hP hc h𝒰 hzS hB in
lemma ev_marks (s : ℕ) : ∀ᶠ n in 𝒰, z ∈ R.S n ∧ s ≤ R.M n ∧
    MarkRec (R.st n s z.1 z.2) (R.X n z.1 z.2) (R.mD s) (R.mA s) (R.md s) (R.mg s) c C := by
  filter_upwards [hzS, h𝒰 (hP.marks s), h𝒰 (hB.M_lim.eventually_ge_atTop s)] with n h1 h2 h3
  exact ⟨h1, h3, mark_rec hR hP n h3 h1 (h2 z h1)⟩

variable [IsMarkovKernel R.law] (hX : EnvSeq (R.law z.2) 𝒰 R.L (fun n => R.X n z.1 z.2))

include hB hR hP hc h𝒰 hzS hX in
/-- The mass of the limit law is bounded below. -/
lemma mass_low (s : ℕ) : (c / C) ^ 2 * c ≤ ∫ y, R.pS hc s y ^ 2 ∂(R.law z.2) := by
  refine ge_of_tendsto (hX.emp ⟨fun y => R.pS hc s y ^ 2, by fun_prop⟩) ?_
  filter_upwards [ev_marks hB hR hP hc h𝒰 hzS s] with n ⟨h1, h2, h3⟩
  have hC := (C_pos hR hc h1).1
  have hN : (0 : ℝ) < (R.L n : ℝ) ^ 3 := by have := NeZero.pos (R.L n); positivity
  have h4 : (R.fin n z.1 z.2).D.card • (c / C) ^ 2 ≤ ∑ x, (R.st n s z.1 z.2).p x ^ 2 := by
    refine (Finset.card_nsmul_le_sum _ (fun x => (R.st n s z.1 z.2).p x ^ 2) _ fun x hx => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
    obtain ⟨b1, b2, b3, b4⟩ := h3.bounds x (D_anti hR h2 le_rfl h1 hx)
    exact pow_le_pow_left₀ (by positivity) (div_le_div₀ (hc.le.trans b3) b3 (hc.trans_le b1) b2) 2
  have h5 := hR.dense n z h1
  rw [nsmul_eq_mul] at h4
  change _ ≤ avg (R.L n) fun x => pM c hc (R.mA s) (R.md s) (R.X n z.1 z.2 x) ^ 2
  simp only [h3.pM_eq hc]
  rw [avg, le_inv_mul_iff₀ hN]
  calc _ = (c * (R.L n : ℝ) ^ 3) * (c / C) ^ 2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h5 (sq_nonneg _)).trans h4

include hB hR hP hc h𝒰 hzS hX in
lemma num_le (s : ℕ) {b : C(R.Env, ℂ)} {B : ℝ} (hb : ∀ y, ‖b y‖ ≤ B) : ‖∫ y, (R.pS hc s y : ℂ) * b y ∂(R.law z.2)‖ ≤ C / c * B := by
  refine le_of_tendsto (hX.empC (rmul (R.pS hc s) b)).norm ?_
  filter_upwards [ev_marks hB hR hP hc h𝒰 hzS s] with n ⟨h1, h2, h3⟩
  have hC := (C_pos hR hc h1).1
  refine (norm_cavg_le _).trans (avg_le_of fun x => ?_)
  change ‖(pM c hc (R.mA s) (R.md s) (R.X n z.1 z.2 x) : ℂ) * b _‖ ≤ _
  obtain ⟨a1, a2⟩ := p_mem hR hc h2 h1 x
  rw [h3.pM_eq hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg a1]
  exact mul_le_mul a2 (hb _) (norm_nonneg _) (by positivity)

include hB hR hP hc h𝒰 hzS hX in
lemma amp_le (hC : 0 < C) (s : ℕ) (F : Finset Site3D) {b : C(R.Env, ℂ)} {B : ℝ} (hBp : 0 ≤ B) (hb : ∀ y, ‖b y‖ ≤ B) (k : Fin 3 → ℝ) :
    ‖amp hX.law F (R.cS s) (R.pS hc s) b k‖ ≤ A0 c C B := by
  have h1 := mass_low hB hR hP hc h𝒰 hzS hX s
  have h2 := num_le hB hR hP hc h𝒰 hzS hX s hb
  have h3 := kap_nonneg hX.law F (R.cS s) k
  have h4 : 0 < (c / C) ^ 2 * c := by positivity
  rw [amp, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), A0]
  exact div_le_div₀ (by positivity) h2 h4 (by linarith)

include hB hR hE hP hc hθ he he1 hsum h𝒰 hzS hX in
/-- **Response of the final kernel to a slow plane wave with a local profile.** -/
theorem response {k : Fin 3 → ℝ} {ψ : ∀ n, Torus3D (R.L n) → ℂ} {ep : ℕ → Site3D → ℂ} (hψ : Phase 𝒰 R.L R.T k ψ ep)
    {b : C(R.Env, ℂ)} {B : ℝ} (hBp : 0 ≤ B) (hb : ∀ y, ‖b y‖ ≤ B) {s : ℕ} (hs : 16 * tl e s ≤ 1) {ε₀ : ℝ} (hε : 0 < ε₀) (hε1 : ε₀ ≤ 1 / 4)
    {F : Finset Site3D} (hF : R.Trunc C θ s ε₀ F) :
    ∀ᶠ n in 𝒰, avg (R.L n) (fun x => ‖rapp ((R.fin n z.1 z.2).F (R.T n)) (fun x => ψ n x * b (R.X n z.1 z.2 x)) x -
      (R.fin n z.1 z.2).p x * (ψ n x * amp hX.law F (R.cS s) (R.pS hc s) b k)‖ ^ 2) ≤
        Kr c C B * (tl e s + rem (R.st n s z.1 z.2) (R.fin n z.1 z.2) + ε₀) := by
  obtain ⟨n₀, hn₀⟩ := hzS.exists
  have hC := (C_pos hR hc hn₀).1
  obtain ⟨r, bt, δF, hδF, hcov, hbt, hFt, hκ⟩ := hF.ex
  have hτ := hB.τ_pos s
  have hT0 : Tendsto R.T 𝒰 (𝓝 0) := hB.T_lim.mono_left h𝒰
  have hTp : ∀ n, 0 < R.T n := fun n => hB.t_pos n _
  have hts : Tendsto (fun n => R.t n s) 𝒰 (𝓝 (R.τ s)) := (hB.t_lim s).mono_left h𝒰
  have hbθ : 0 < 2 * θ * R.τ s := by positivity
  have hKe := Kext_nonneg r hbθ hC
  have hmass : 0 < ∫ y, R.pS hc s y ^ 2 ∂(R.law z.2) := lt_of_lt_of_le (by positivity) (mass_low hB hR hP hc h𝒰 hzS hX s)
  set a := amp hX.law F (R.cS s) (R.pS hc s) b k with ha
  have haA : ‖a‖ ≤ A0 c C B := amp_le hB hR hP hc h𝒰 hzS hX hC s F hBp hb k
  have hA0 : 0 ≤ A0 c C B := (norm_nonneg _).trans haA
  -- the frozen problem
  obtain ⟨φ, hφ⟩ := frozen_trial hX hψ F (R.cS s) (R.pS hc s) b hTp hT0 hmass hε
  have hlow := frozen_lower hX hψ F (R.cS s) (R.pS hc s) b hTp hT0 hmass hε (R := 2 * (B / (c / C))) (by positivity)
    √(Kext r (2 * θ * R.τ s) C * (2 * B ^ 2) * (2 / R.τ s))
  have hJB : Jmin hX.law F (R.cS s) (R.pS hc s) b k ≤ B ^ 2 := by
    have h1 : 0 ≤ ‖∫ x, (R.pS hc s x : ℂ) * b x ∂(R.law z.2)‖ ^ 2 / ((∫ x, R.pS hc s x ^ 2 ∂(R.law z.2)) + kap hX.law F (R.cS s) k) :=
      div_nonneg (sq_nonneg _) (add_nonneg hmass.le (kap_nonneg _ _ _ _))
    have h2 : ∫ x, ‖b x‖ ^ 2 ∂(R.law z.2) ≤ B ^ 2 := by
      have h3 := integral_mono_of_nonneg (μ := R.law z.2) (Eventually.of_forall fun x => sq_nonneg ‖b x‖) (integrable_const (B ^ 2))
        (Eventually.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)
      simpa using h3
    rw [Jmin]; linarith
  -- events
  have hT1 : ∀ᶠ n in 𝒰, R.T n < ε₀ * (R.τ s / 2) := hT0.eventually (gt_mem_nhds (by positivity))
  have ht1 : ∀ᶠ n in 𝒰, R.t n s < 2 * R.τ s := hts.eventually (gt_mem_nhds (by linarith))
  have ht2 : ∀ᶠ n in 𝒰, R.τ s / 2 < R.t n s := hts.eventually (lt_mem_nhds (by linarith))
  have hρ : Tendsto (fun n => (R.t n s / R.τ s) ^ 2) 𝒰 (𝓝 1) := by
    have := (hts.div_const (R.τ s)).pow 2
    rwa [div_self hτ.ne', one_pow] at this
  have hρ1 := hρ.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ε₀ by linarith))
  have hρ0 := hρ.eventually (lt_mem_nhds (show 1 - ε₀ < (1 : ℝ) by linarith))
  have heM : ∀ᶠ n in 𝒰, e (R.M n) < ε₀ := ((hsum.tendsto_atTop_zero.comp hB.M_lim).mono_left h𝒰).eventually (gt_mem_nhds hε)
  have hsm : Tendsto (fun n => √(R.T n) * ‖φ‖) 𝒰 (𝓝 0) := by
    have := (((Real.continuous_sqrt.tendsto 0).comp hT0).mul_const ‖φ‖)
    rwa [Real.sqrt_zero, zero_mul] at this
  set ε₁ := min 1 (√ε₀ / (C / c)) / (A0 c C B + 1) with hε₁
  have hε₁0 : 0 < ε₁ := by have := Real.sqrt_pos.2 hε; positivity
  have hsm' := hsm.eventually (gt_mem_nhds hε₁0)
  filter_upwards [ev_marks hB hR hP hc h𝒰 hzS s, h𝒰 hcov, hφ, hlow, hT1, ht1, ht2, hρ1, hρ0, heM, hsm'] with
    n ⟨hz, hsM, hM⟩ hcv h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hf := fin_rec hB hR hE hc hθ he he1 hz
  have htsp : 0 < R.t n s := hB.t_pos n s
  have hα : R.T n / R.t n s ≤ ε₀ := by
    rw [div_le_iff₀ htsp]; nlinarith
  have htl : 0 ≤ tl e s := tsum_nonneg fun i => he _
  -- the trial field
  set v₁ := trial (R.T n) (R.X n z.1 z.2) (ψ n) a φ with hv₁
  have hφb : ∀ x, ‖Complex.I * (√(R.T n) : ℝ) * φ (R.X n z.1 z.2 x)‖ ≤ ε₁ := fun x => by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (Real.sqrt_nonneg _)).trans h9.le
  have hdv : ∀ x, ‖v₁ x - ψ n x * a‖ ≤ min 1 (√ε₀ / (C / c)) := fun x => by
    have e1 : v₁ x - ψ n x * a = ψ n x * (a * (Complex.I * (√(R.T n) : ℝ) * φ (R.X n z.1 z.2 x))) := by rw [hv₁, trial]; ring
    rw [e1, norm_mul, hψ.norm_one, one_mul, norm_mul]
    calc _ ≤ (A0 c C B + 1) * ε₁ := mul_le_mul (by linarith) (hφb x) (norm_nonneg _) (by positivity)
      _ = _ := by rw [hε₁]; field_simp
  have hv₁b : ∀ x, ‖v₁ x‖ ≤ A0 c C B + 1 := fun x => by
    have e1 : v₁ x = ψ n x * a + (v₁ x - ψ n x * a) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((hdv x).trans (min_le_left _ _)))
    rw [norm_mul, hψ.norm_one, one_mul]; exact haA
  have hdet := resp_det hM hf (D_anti hR hsM le_rfl hz) (τ := R.τ s) (ts := R.t n s) (η := 8 * tl e s) (ε₀ := ε₀) (bθ := 2 * θ * R.τ s)
    (δF := δF) (s₀ := tl e s) (B := B) (A₁ := A0 c C B + 1) (J := Jmin hX.law F (R.cS s) (R.pS hc s) b k) hτ htsp (by positivity) (by linarith)
    hε.le hε1 hα h7.le h6.le (fun f hf' => inv_bdd hB hR hE hc hθ hsM hz hf') hbθ
    (fun f hf' => (hE.broad n s hsM z hz f hf').2.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_right (by nlinarith) (invLap_nn f)) _) hC.le))
    (fun f hf' => affine_iter hB hR hc hθ.le hE he he1 hsum hsM le_rfl hz (by change 4 * tl e s ≤ 1; linarith) hf')
    (hcv z hz) hbt hFt ?_ htl (p_change hR hc he hsum hsM hz) hBp (b := b) (ψ := ψ n) (fun x => by
      rw [norm_mul, hψ.norm_one, one_mul]; exact hb _) hv₁b (by linarith) hJB h1 (fun v hv1 hv2 => h2 v hv1 fun j => (hv2 j).trans ?_)
  · -- conclusion
    have hrem := rem_nonneg (R.st n s z.1 z.2) (R.fin n z.1 z.2)
    set ρ := rem (R.st n s z.1 z.2) (R.fin n z.1 z.2) with hρd
    set Km := Kmass (C / c) (A0 c C B + 1 + 2 * (B / (c / C))) B with hKm
    have hKm0 : 0 ≤ Km := Kmass_nonneg (by positivity) (by positivity) hBp
    have hKf : 0 ≤ Kfin c C c B := by unfold Kfin; positivity
    have hpt : ∀ x, ‖rapp ((R.fin n z.1 z.2).F (R.T n)) (fun x => ψ n x * b (R.X n z.1 z.2 x)) x -
        (R.fin n z.1 z.2).p x * (ψ n x * a)‖ ^ 2 ≤ 2 * ‖rapp ((R.fin n z.1 z.2).F (R.T n)) (fun x => ψ n x * b (R.X n z.1 z.2 x)) x -
        (R.fin n z.1 z.2).p x * v₁ x‖ ^ 2 + 2 * ε₀ := fun x => by
      have e1 : rapp ((R.fin n z.1 z.2).F (R.T n)) (fun x => ψ n x * b (R.X n z.1 z.2 x)) x - (R.fin n z.1 z.2).p x * (ψ n x * a) =
          (rapp ((R.fin n z.1 z.2).F (R.T n)) (fun x => ψ n x * b (R.X n z.1 z.2 x)) x - (R.fin n z.1 z.2).p x * v₁ x) +
            (R.fin n z.1 z.2).p x * (v₁ x - ψ n x * a) := by ring
      rw [e1]
      refine (norm_sq_two _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) _)
      have q1 : 0 ≤ (R.fin n z.1 z.2).p x := (p_mem hR hc (le_refl (R.M n)) hz x).1
      have q2 : (R.fin n z.1 z.2).p x ≤ C / c := (p_mem hR hc (le_refl (R.M n)) hz x).2
      have h10 : ‖((R.fin n z.1 z.2).p x : ℂ) * (v₁ x - ψ n x * a)‖ ≤ √ε₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg q1]
        calc _ ≤ C / c * (√ε₀ / (C / c)) := mul_le_mul q2 ((hdv x).trans (min_le_right _ _)) (norm_nonneg _) (by positivity)
          _ = _ := by field_simp
      calc _ ≤ √ε₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h10 2
        _ = _ := Real.sq_sqrt hε.le
    refine (avg_mono hpt).trans ?_
    rw [avg_add, avg_smul, avg_const]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left hdet zero_le_two) _).trans ?_
    rw [Kr, ← hKm]
    exact resp_fin hKm0 hKf (by positivity) hrem hε.le hα h8.le
  · -- truncation error
    have h10 : 0 ≤ C ^ 2 * δF * Kext r (2 * θ * R.τ s) C := by positivity
    nlinarith
  · -- gradient bound
    rw [Real.sq_sqrt (by positivity)]
    have h10 : R.T n / R.t n s ≤ 2 / R.τ s * R.T n := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ htsp hτ]; nlinarith [hTp n]
    calc _ ≤ Kext r (2 * θ * R.τ s) C * (2 * B ^ 2) * (2 / R.τ s * R.T n) := mul_le_mul_of_nonneg_left h10 (by positivity)
      _ = _ := by ring

end

end RunData

end

end Anderson3D.Diffu
