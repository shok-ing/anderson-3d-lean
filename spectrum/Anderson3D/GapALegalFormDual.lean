import Anderson3D.GapALegalFormEnergy
import Anderson3D.GapALegalSweep

/-!
# Part A, O1: the two-port comparison `hX_rel` from per-tile form records

* `EnergySeq.TileForms`: bound of the cumulative form record of each tile by the LOCAL split energy
  (ports of the test cube, lattice gradient on a fixed neighbourhood, no mass term, for
  every lattice function `v`) plus a far part.
* `EnergySeq.records_le`: volume-free sum over tiles.
* `two_port_split_le`: the entering broad comparison form dominates the global split energy of the
  duplicated ports.
* `hX_rel_of_sweep`: `hX_rel` of `GapALegal.broad_sharp_pre_of_endpoint`.
* `quotient_of_small_mass`: a record bound in a norm with a small extra mass gives the norm used
  here, by a Poincaré inequality.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools TrialUpdates
open scoped Pointwise

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Split energy of `f` with the lattice function `v`, on ports `Q` and gradient set `R`. -/
def splitE {Ω : Type*} (site : Ω → Torus3D L) (b : ℝ) (Q : Finset Ω) (R : Finset (Torus3D L))
    (f : Ω → ℂ) (v : Torus3D L → ℂ) : ℝ :=
  (∑ p ∈ Q, ‖f p - v (site p)‖ ^ 2) + b⁻¹ * ∑ x ∈ R, ∑ d : Fin 3, ‖v (x + torusBasis L d) - v x‖ ^ 2

omit [NeZero L] in
lemma splitE_nonneg {Ω : Type*} (site : Ω → Torus3D L) {b : ℝ} (hb : 0 ≤ b) (Q : Finset Ω)
    (R : Finset (Torus3D L)) (f : Ω → ℂ) (v : Torus3D L → ℂ) : 0 ≤ splitE site b Q R f v :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (inv_nonneg.2 hb)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

omit [NeZero L] in
/-- A record that kills constants and is small in the norm with extra mass `κ` is small in the split
norm without mass, once `κ` times the Poincaré constant is at most `b⁻¹`. -/
theorem quotient_of_small_mass {Ω : Type*} (site : Ω → Torus3D L) {b κ δ C_P : ℝ} (hκ : 0 ≤ κ)
    (hδ : 0 ≤ δ) (Q : Finset Ω) (Q₀ R : Finset (Torus3D L)) (Λ : (Ω → ℂ) → ℝ)
    (hconst : ∀ (f : Ω → ℂ) (c : ℂ), Λ (fun p => f p - c) = Λ f)
    (hrec : ∀ (f : Ω → ℂ) (v : Torus3D L → ℂ),
      |Λ f| ≤ δ * (splitE site b Q R f v + κ * ∑ x ∈ Q₀, ‖v x‖ ^ 2))
    (hP : ∀ v : Torus3D L → ℂ, ∃ c : ℂ, ∑ x ∈ Q₀, ‖v x - c‖ ^ 2 ≤
      C_P * ∑ x ∈ R, ∑ d : Fin 3, ‖v (x + torusBasis L d) - v x‖ ^ 2)
    (hsmall : κ * C_P ≤ b⁻¹) (f : Ω → ℂ) (v : Torus3D L → ℂ) :
    |Λ f| ≤ 2 * δ * splitE site b Q R f v := by
  obtain ⟨c, hc⟩ := hP v
  have h := hrec (fun p => f p - c) (fun x => v x - c)
  rw [hconst] at h
  have hs : splitE site b Q R (fun p => f p - c) (fun x => v x - c) = splitE site b Q R f v := by
    unfold splitE; congr 1
    · exact Finset.sum_congr rfl fun p _ => by congr 2; ring
    · congr 1
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by congr 2; ring
  rw [hs] at h
  set G := ∑ x ∈ R, ∑ d : Fin 3, ‖v (x + torusBasis L d) - v x‖ ^ 2 with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : κ * ∑ x ∈ Q₀, ‖v x - c‖ ^ 2 ≤ b⁻¹ * G := by
    calc κ * ∑ x ∈ Q₀, ‖v x - c‖ ^ 2 ≤ κ * (C_P * G) := mul_le_mul_of_nonneg_left hc hκ
      _ = (κ * C_P) * G := by ring
      _ ≤ b⁻¹ * G := mul_le_mul_of_nonneg_right hsmall hG0
  have h2 : b⁻¹ * G ≤ splitE site b Q R f v := by
    unfold splitE; linarith [Finset.sum_nonneg fun p (_ : p ∈ Q) => sq_nonneg ‖f p - v (site p)‖]
  calc |Λ f| ≤ δ * (splitE site b Q R f v + κ * ∑ x ∈ Q₀, ‖v x - c‖ ^ 2) := h
    _ ≤ δ * (splitE site b Q R f v + splitE site b Q R f v) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ
    _ = _ := by ring

namespace EnergySeq

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (Q : EnergySeq Ω)

/-- **Per-tile form records of a successful sweep.** Tile `a` owns the steps from `bd a` to
`bd (a + 1)`; its cumulative form record (conversion corrections included) is bounded by the local
split energy with factor `ε_L`, up to a far part `Fa a`; the far parts of all tiles together are at most `δ`
times the global split energy. -/
structure TileForms (site : Ω → Torus3D L) (b : ℝ) (N : ℕ) (bd : ℕ → ℕ) (Qa : ℕ → Finset Ω)
    (Ra : ℕ → Finset (Torus3D L)) (ε_L : ℝ)
    (Fa : ℕ → (Ω → ℂ) → (Torus3D L → ℂ) → ℝ) (δ : ℝ) : Prop where
  bd_zero : bd 0 = 0
  bd_mono : Monotone bd
  bd_last : bd N = Q.n
  far : ∀ f v, ∑ a ∈ Finset.range N, Fa a f v ≤ δ * splitE site b Finset.univ Finset.univ f v
  small : ∀ a < N, ∀ (f : Ω → ℂ) (v : Torus3D L → ℂ),
    |∑ k ∈ Finset.Ico (bd a) (bd (a + 1)), Q.stepRec k f| ≤
      ε_L * splitE site b (Qa a) (Ra a) f v + Fa a f v

omit [Fintype Ω] [DecidableEq Ω] in
lemma sum_tiles (F : ℕ → ℝ) (bd : ℕ → ℕ) (h0 : bd 0 = 0) (hm : Monotone bd) (N : ℕ) :
    ∑ k ∈ Finset.range (bd N), F k = ∑ a ∈ Finset.range N, ∑ k ∈ Finset.Ico (bd a) (bd (a + 1)), F k := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.sum_range_add_sum_Ico _ (hm (Nat.le_succ N))]

omit [Fintype Ω] in
lemma overlap_sum {κ : Type*} [DecidableEq κ] [Fintype κ] {N M_ov : ℕ} (Qa : ℕ → Finset κ)
    (hov : ∀ p, ((Finset.range N).filter fun a => p ∈ Qa a).card ≤ M_ov) (g : κ → ℝ) (hg : ∀ p, 0 ≤ g p) :
    ∑ a ∈ Finset.range N, ∑ p ∈ Qa a, g p ≤ M_ov * ∑ p, g p := by
  have h1 : ∀ a, ∑ p ∈ Qa a, g p = ∑ p, if p ∈ Qa a then g p else 0 := fun a => by simp
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hov p)) (hg p)

/-- **Volume-free sum of the tile form records**. -/
theorem records_le {site : Ω → Torus3D L} {b ε_L : ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε_L) {N M_ov : ℕ}
    {bd : ℕ → ℕ} {Qa : ℕ → Finset Ω} {Ra : ℕ → Finset (Torus3D L)}
    {Fa : ℕ → (Ω → ℂ) → (Torus3D L → ℂ) → ℝ} {δ : ℝ} (h : Q.TileForms site b N bd Qa Ra ε_L Fa δ)
    (hovQ : ∀ p, ((Finset.range N).filter fun a => p ∈ Qa a).card ≤ M_ov)
    (hovR : ∀ x, ((Finset.range N).filter fun a => x ∈ Ra a).card ≤ M_ov)
    (f : Ω → ℂ) (v : Torus3D L → ℂ) :
    |∑ k ∈ Finset.range Q.n, Q.stepRec k f| ≤
      (M_ov * ε_L + δ) * splitE site b Finset.univ Finset.univ f v := by
  rw [← h.bd_last, sum_tiles _ bd h.bd_zero h.bd_mono]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun a ha => h.small a (Finset.mem_range.mp ha) f v).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_mul]
  have h1 := overlap_sum (N := N) Qa hovQ (fun p : Ω => ‖f p - v (site p)‖ ^ 2) fun _ => sq_nonneg _
  have h2 := overlap_sum (N := N) Ra hovR
    (fun x : Torus3D L => ∑ d : Fin 3, ‖v (x + torusBasis L d) - v x‖ ^ 2)
    fun x => Finset.sum_nonneg fun d _ => sq_nonneg ‖v (x + torusBasis L d) - v x‖
  have h3 : ∑ a ∈ Finset.range N, splitE site b (Qa a) (Ra a) f v ≤
      M_ov * splitE site b Finset.univ Finset.univ f v := by
    unfold splitE
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    have h4 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hb)
    linarith
  have h5 := mul_le_mul_of_nonneg_left h3 hε
  linarith [h.far f v]

end EnergySeq

/-! ## The entering form dominates the split energy of the duplicated ports -/

/-- Site of a port. -/
def portSiteOf {A : Finset (Torus3D L)} : {i // i ∈ A} ⊕ {i // i ∈ A} → Torus3D L :=
  Sum.elim Subtype.val Subtype.val

lemma portDirichlet_smul {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (F : Matrix Ω Ω ℝ) (a : ℝ) (f : Ω → ℂ) :
    portDirichlet p F ((a : ℂ) • f) = a ^ 2 * portDirichlet p F f := by
  unfold portDirichlet
  rw [mul_left_comm]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

lemma twoPort_smul {Ω : Type*} [Fintype Ω] (w q : ℝ) (p : Ω → ℝ) (F : Matrix Ω Ω ℝ) (a : ℝ)
    (f : Ω ⊕ Ω → ℂ) : twoPortDirichlet w q p F ((a : ℂ) • f) = a ^ 2 * twoPortDirichlet w q p F f :=
  portDirichlet_smul _ _ a f

/-- **Two-port version of `E_b ≤ C D`**. -/
theorem two_port_split_le {A : Finset (Torus3D L)} (hA : A.Nonempty) {w q b C m₀ : ℝ} (hw : 0 < w)
    (hwq' : w ≤ q) (hwq : w + q = 1) (hb : 0 < b) (hC : 0 < C) (hm : 0 < m₀)
    (p : {i // i ∈ A} → ℝ) (F : Matrix {i // i ∈ A} {i // i ∈ A} ℝ) (hF : ∀ i j, F i j = F j i)
    (hM : ∀ i, m₀ ≤ p i * ∑ j, F i j * p j) (hD : ∀ f, 0 ≤ portDirichlet p F f)
    (hbdd : ∀ z : {i // i ∈ A} → ℂ, ∑ i, z i = 0 → BddAbove (dualSet (portDirichlet p F) z))
    (hup : ∀ z : {i // i ∈ A} → ℂ, ∑ i, z i = 0 → SweepCommit.dualForm (portDirichlet p F) z ≤
      C * (Traces.vecNormSq z + b * torusInvLap L fun x => if hx : x ∈ A then z ⟨x, hx⟩ else 0))
    (f : {i // i ∈ A} ⊕ {i // i ∈ A} → ℂ) : ∃ v : Torus3D L → ℂ,
      splitE portSiteOf b Finset.univ Finset.univ f v ≤
        (4 * C + 2 / (w * m₀)) * twoPortDirichlet w q p F f := by
  set f₁ : {i // i ∈ A} → ℂ := fun i => f (.inl i)
  set f₂ : {i // i ∈ A} → ℂ := fun i => f (.inr i)
  have hf : f = Sum.elim f₁ f₂ := by funext x; cases x <;> rfl
  let fb : {i // i ∈ A} → ℂ := fun i => (w : ℂ) * f₁ i + (q : ℂ) * f₂ i
  obtain ⟨v, hv⟩ := exists_split_le hA hb hC (portDirichlet p F) (portDirichlet_smul p F) hbdd hup fb
  refine ⟨v, ?_⟩
  have hdec := twoPort_dirichlet_decomp hw.le (hw.le.trans hwq') hwq p F hF f₁ f₂
  dsimp only at hdec
  rw [← hf] at hdec
  set FL := ∑ i, (p i * ∑ j, F i j * p j) * (w * ‖f₁ i - fb i‖ ^ 2 + q * ‖f₂ i - fb i‖ ^ 2) with hFL
  have hdec' : twoPortDirichlet w q p F f = portDirichlet p F fb + FL := hdec
  have hsq : ∀ a b' c : ℂ, ‖a - c‖ ^ 2 ≤ 2 * ‖a - b'‖ ^ 2 + 2 * ‖b' - c‖ ^ 2 := fun a b' c => by
    have h1 : ‖a - c‖ ≤ ‖a - b'‖ + ‖b' - c‖ := norm_sub_le_norm_sub_add_norm_sub a b' c
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖a - b'‖ - ‖b' - c‖)]
  have hfl : ∑ i, (‖f₁ i - fb i‖ ^ 2 + ‖f₂ i - fb i‖ ^ 2) ≤ (1 / (w * m₀)) * FL := by
    rw [hFL, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : 0 ≤ ‖f₁ i - fb i‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖f₂ i - fb i‖ ^ 2 := sq_nonneg _
    have h3 : w * (‖f₁ i - fb i‖ ^ 2 + ‖f₂ i - fb i‖ ^ 2) ≤
        w * ‖f₁ i - fb i‖ ^ 2 + q * ‖f₂ i - fb i‖ ^ 2 := by nlinarith
    have h4 : 0 ≤ w * (‖f₁ i - fb i‖ ^ 2 + ‖f₂ i - fb i‖ ^ 2) := by positivity
    have h5 : m₀ * (w * (‖f₁ i - fb i‖ ^ 2 + ‖f₂ i - fb i‖ ^ 2)) ≤
        (p i * ∑ j, F i j * p j) * (w * ‖f₁ i - fb i‖ ^ 2 + q * ‖f₂ i - fb i‖ ^ 2) :=
      mul_le_mul (hM i) h3 h4 (hm.le.trans (hM i))
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (mul_pos hw hm)]
    linarith
  have hsplit : splitE portSiteOf b Finset.univ Finset.univ f v ≤
      2 * ∑ i, (‖f₁ i - fb i‖ ^ 2 + ‖f₂ i - fb i‖ ^ 2) +
        4 * ((∑ i, ‖fb i - v i.1‖ ^ 2) + b⁻¹ * torusGradNormSq L v) := by
    have h1 : ∑ x : {i // i ∈ A} ⊕ {i // i ∈ A}, ‖f x - v (portSiteOf x)‖ ^ 2 ≤
        2 * ∑ i, (‖f₁ i - fb i‖ ^ 2 + ‖f₂ i - fb i‖ ^ 2) + 4 * ∑ i, ‖fb i - v i.1‖ ^ 2 := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := hsq (f₁ i) (fb i) (v i.1)
      have h2 := hsq (f₂ i) (fb i) (v i.1)
      change ‖f₁ i - v i.1‖ ^ 2 + ‖f₂ i - v i.1‖ ^ 2 ≤ _
      linarith
    have h2 : 0 ≤ b⁻¹ * torusGradNormSq L v := mul_nonneg (inv_pos.mpr hb).le (grad_nonneg v)
    unfold splitE
    change _ + b⁻¹ * torusGradNormSq L v ≤ _
    linarith
  have hFL0 : 0 ≤ FL := Finset.sum_nonneg fun i _ => mul_nonneg (hm.le.trans (hM i))
    (add_nonneg (mul_nonneg hw.le (sq_nonneg _)) (mul_nonneg (hw.le.trans hwq') (sq_nonneg _)))
  rw [hdec']
  have h6 : 0 ≤ 4 * C * FL := by positivity
  have h7 : 0 ≤ 2 / (w * m₀) * portDirichlet p F fb := mul_nonneg (by positivity) (hD fb)
  calc _ ≤ 2 * ((1 / (w * m₀)) * FL) + 4 * (C * portDirichlet p F fb) := by linarith
    _ ≤ _ := by
      have : 2 * ((1 / (w * m₀)) * FL) = 2 / (w * m₀) * FL := by ring
      rw [this]; nlinarith

/-! ## The endpoint relation -/

/-- Unconditional scaling of the dual form. -/
lemma dualForm_scale' {Ω : Type*} [Fintype Ω] (D : (Ω → ℂ) → ℝ) (z : Ω → ℂ) {c : ℝ} (hc : 0 < c)
    (h2 : ∀ (a : ℝ) (f : Ω → ℂ), D ((a : ℂ) • f) = a ^ 2 * D f) :
    SweepCommit.dualForm (fun f => c * D f) z = c⁻¹ * SweepCommit.dualForm D z := by
  have hset : dualSet (fun f => c * D f) z = c⁻¹ • dualSet D z := by
    ext y
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨_, ⟨(c : ℂ) • f, rfl⟩, ?_⟩
      rw [Traces.cInner_smul_right, Complex.re_ofReal_mul, h2, smul_eq_mul]
      field_simp
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
      refine ⟨((c⁻¹ : ℝ) : ℂ) • f, ?_⟩
      dsimp only
      rw [Traces.cInner_smul_right, Complex.re_ofReal_mul, h2, smul_eq_mul]
      field_simp
  change sSup (dualSet _ z) = c⁻¹ * sSup (dualSet D z)
  rw [hset, Real.sSup_smul_of_nonneg (inv_pos.mpr hc).le, smul_eq_mul]

/-- **O1: `hX_rel` from per-tile form records.** The port sequence `Q` starts at the duplicated
entering form and ends at the reserve ports of the survivors, where it equals `q` times the
post-sweep Dirichlet form (`P_res = √q p_new`, `T_res = h_new`). -/
theorem hX_rel_of_sweep (P : ScaleParams) (st_in st_sw : GlobalStageState L)
    (hS : st_sw.activeSet ⊆ st_in.activeSet) (hne : st_in.activeSet.Nonempty) (hwq' : P.w ≤ P.q)
    (hb : 0 < st_in.t0 * st_in.t) {m₀ c_b C_b : ℝ} (hm : 0 < m₀) (hcb : 0 < c_b) (hCb : 0 < C_b)
    (hp : ∀ i ∈ st_in.activeSet, 0 < st_in.siteP i)
    (hFsym : ∀ i j, st_in.activeF i j = st_in.activeF j i)
    (hM : ∀ i : {i // i ∈ st_in.activeSet},
      m₀ ≤ st_in.siteP i.1 * ∑ j, st_in.activeF i j * st_in.siteP j.1)
    (hbroad_in : ∀ z : {i // i ∈ st_in.activeSet} → ℂ, (∑ i, z i = 0) →
      c_b * (Traces.vecNormSq z + st_in.t0 * st_in.t * torusInvLap L (st_in.zeroPadActive z)) ≤
          st_in.activeInvForm z ∧
        st_in.activeInvForm z ≤
          C_b * (Traces.vecNormSq z + st_in.t0 * st_in.t * torusInvLap L (st_in.zeroPadActive z)))
    (Q : EnergySeq ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet})) (hL : Q.Laws)
    (h0 : Q.D 0 = twoPortDirichlet P.w P.q (fun i => st_in.siteP i.1) st_in.activeF)
    (hSn : ∀ p, p ∈ Q.S Q.n ↔ ∃ b : {i // i ∈ st_sw.activeSet}, p = Sum.inr ⟨b.1, hS b.2⟩)
    (hDn : ∀ f, Q.D Q.n f = P.q * st_sw.activeDirichlet fun b => f (Sum.inr ⟨b.1, hS b.2⟩))
    {N M_ov : ℕ} {bd : ℕ → ℕ} {Qa : ℕ → Finset ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet})}
    {Ra : ℕ → Finset (Torus3D L)} 
    {Fa : ℕ → (({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet}) → ℂ) → (Torus3D L → ℂ) → ℝ} {δ ε_a ε_L : ℝ}
    (hεa : 0 ≤ ε_a) (hδ : 0 ≤ δ)
    (hT : Q.TileForms portSiteOf (st_in.t0 * st_in.t) N bd Qa Ra ε_a Fa δ)
    (hovQ : ∀ p, ((Finset.range N).filter fun a => p ∈ Qa a).card ≤ M_ov)
    (hovR : ∀ x, ((Finset.range N).filter fun a => x ∈ Ra a).card ≤ M_ov)
    (hε : (M_ov * ε_a + δ) * (4 * C_b + 2 / (P.w * m₀)) ≤ ε_L) (hε1 : ε_L < 1) :
    ∀ z : {i // i ∈ st_sw.activeSet} → ℂ, (∑ i, z i = 0) →
      let zA : {i // i ∈ st_in.activeSet} → ℂ := fun i => if hi : i.1 ∈ st_sw.activeSet then z ⟨i.1, hi⟩ else 0
      (1 + ε_L)⁻¹ * (P.q * SweepCommit.dualForm (twoPortDirichlet P.w P.q (fun i => st_in.siteP i.1) st_in.activeF) (Sum.elim 0 zA)) ≤
          st_sw.activeInvForm z ∧
        st_sw.activeInvForm z ≤
          (1 - ε_L)⁻¹ * (P.q * SweepCommit.dualForm (twoPortDirichlet P.w P.q (fun i => st_in.siteP i.1) st_in.activeF) (Sum.elim 0 zA)) := by
  intro z hz zA
  set p : {i // i ∈ st_in.activeSet} → ℝ := fun i => st_in.siteP i.1 with hpdef
  set D₀ := twoPortDirichlet P.w P.q p st_in.activeF with hD₀
  have hDnn : ∀ f, 0 ≤ portDirichlet p st_in.activeF f :=
    activeDirichlet_nonneg st_in fun i hi => (hp i hi).le
  have hlow : ∀ z : {i // i ∈ st_in.activeSet} → ℂ, ∑ i, z i = 0 →
      c_b * Traces.vecNormSq z ≤ SweepCommit.dualForm (portDirichlet p st_in.activeF) z := fun z hz => by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hcb.le) (hbroad_in z hz).1
    have := mul_nonneg hb.le (GapALegal.invLap_nonneg L (st_in.zeroPadActive z))
    linarith
  have hbdd : ∀ z : {i // i ∈ st_in.activeSet} → ℂ, ∑ i, z i = 0 →
      BddAbove (dualSet (portDirichlet p st_in.activeF) z) :=
    fun z hz => dualForm_bddAbove_of_lower_bound _ hcb hDnn hlow z hz
  have hD0nn : ∀ f, 0 ≤ D₀ f := fun f => by rw [← h0]; exact hL.nonneg 0 (Nat.zero_le _) f
  have hC1 : 0 ≤ 4 * C_b + 2 / (P.w * m₀) := by have := P.hw_pos; positivity
  have hs0 : 0 ≤ (M_ov : ℝ) * ε_a + δ :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) hεa) hδ
  have hεL0 : 0 ≤ ε_L := (mul_nonneg hs0 hC1).trans hε
  have hΛ : ∀ f, |∑ k ∈ Finset.range Q.n, Q.stepRec k f| ≤ ε_L * D₀ f := fun f => by
    obtain ⟨v, hv⟩ := two_port_split_le hne P.hw_pos hwq' P.hwq hb hCb hm p st_in.activeF hFsym hM
      hDnn hbdd (fun z hz => (hbroad_in z hz).2) f
    calc _ ≤ _ := Q.records_le hb.le hεa hT hovQ hovR f v
      _ ≤ _ := mul_le_mul_of_nonneg_left hv hs0
      _ = ((M_ov * ε_a + δ) * (4 * C_b + 2 / (P.w * m₀))) * D₀ f := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hε (hD0nn f)
  have htr := Q.traceRel_prefix hL Q.n le_rfl
  rw [h0] at htr
  -- the padded charge
  have hsum : ∀ h : {i // i ∈ st_in.activeSet} → ℂ, (∀ i, i.1 ∉ st_sw.activeSet → h i = 0) →
      ∑ i, h i = ∑ b : {i // i ∈ st_sw.activeSet}, h ⟨b.1, hS b.2⟩ := fun h hh => by
    have hinj : Function.Injective fun b : {i // i ∈ st_sw.activeSet} =>
        (⟨b.1, hS b.2⟩ : {i // i ∈ st_in.activeSet}) := fun a b hab =>
      Subtype.ext (congrArg (fun i : {i // i ∈ st_in.activeSet} => i.1) hab)
    rw [← Finset.sum_image (s := Finset.univ) (f := h) fun a _ b _ hab => hinj hab]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hh i fun hmem => hi ?_).symm
    exact Finset.mem_image.mpr ⟨⟨i.1, hmem⟩, Finset.mem_univ _, rfl⟩
  have hzA : ∀ b : {i // i ∈ st_sw.activeSet}, zA ⟨b.1, hS b.2⟩ = z b := fun b => by simp [zA, b.2]
  have hzA0 : ∀ i, i.1 ∉ st_sw.activeSet → zA i = 0 := fun i hi => by simp [zA, hi]
  have hneut : ∑ i, zA i = 0 := by
    rw [hsum zA hzA0, ← hz]; exact Finset.sum_congr rfl fun b _ => hzA b
  have hsupp : ∀ x ∉ Q.S Q.n, (Sum.elim 0 zA : _ ⊕ _ → ℂ) x = 0 := by
    rintro (i | i) hx
    · rfl
    · exact hzA0 i fun hi => hx ((hSn _).mpr ⟨⟨i.1, hi⟩, rfl⟩)
  have hMpos : ∀ i, 0 < p i * ∑ j, st_in.activeF i j * p j := fun i => hm.trans_le (hM i)
  -- finiteness of the entering dual form at the padded charge
  have hbp : BddAbove (dualSet D₀ (Sum.elim 0 zA)) := by
    by_contra hnb
    have h1 : SweepCommit.dualForm D₀ (Sum.elim 0 zA) = 0 := Real.sSup_of_not_bddAbove hnb
    have h2 := twoPort_dualForm_exact_decomp P.hw_pos P.hq0 P.hwq p st_in.activeF hFsym hMpos 0 zA
      (by rw [zero_add]; exact hbdd zA hneut)
    dsimp only at h2
    rw [← hD₀, h1, zero_add] at h2
    have h3 : 0 ≤ ∑ i, (p i * ∑ j, st_in.activeF i j * p j)⁻¹ *
        (‖(0 : {i // i ∈ st_in.activeSet} → ℂ) i‖ ^ 2 / P.w + ‖zA i‖ ^ 2 / P.q -
          ‖(0 : {i // i ∈ st_in.activeSet} → ℂ) i + zA i‖ ^ 2) := by
      refine Finset.sum_nonneg fun i _ => mul_nonneg (inv_pos.mpr (hMpos i)).le ?_
      have hq1 : P.q ≤ 1 := by linarith [P.hwq, P.hw_pos]
      have : ‖zA i‖ ^ 2 ≤ ‖zA i‖ ^ 2 / P.q := by
        rw [le_div_iff₀ P.hq0]; nlinarith [sq_nonneg ‖zA i‖]
      simp only [Pi.zero_apply, norm_zero, zero_add]
      norm_num; linarith
    have h4 := hlow zA hneut
    have h5 : Traces.vecNormSq zA = 0 := by nlinarith [Traces.vecNormSq_nonneg zA]
    have h6 : zA = 0 := (Replay.vecNormSq_eq_zero_iff zA).mp h5
    refine hnb ⟨0, ?_⟩
    rintro _ ⟨f, rfl⟩
    have h7 : Traces.cInner (Sum.elim 0 zA) f = 0 := by
      rw [h6]; unfold Traces.cInner; rw [Fintype.sum_sum_type]; simp
    rw [h7]; have := hD0nn f; simp only [Complex.zero_re, mul_zero]; linarith
  have hmain := dual_comparison_of_trace hεL0 hε1 htr hΛ (twoPort_smul _ _ _ _) hsupp hbp
  -- the final form in terms of the post-sweep state
  have hend : SweepCommit.dualForm (Q.D Q.n) (Sum.elim 0 zA) = P.q⁻¹ * st_sw.activeInvForm z := by
    have h1 : dualSet (Q.D Q.n) (Sum.elim 0 zA) = dualSet (fun f => P.q * st_sw.activeDirichlet f) z := by
      have hin : ∀ f : {i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet} → ℂ, Traces.cInner (Sum.elim 0 zA) f =
          Traces.cInner z fun b => f (Sum.inr ⟨b.1, hS b.2⟩) := fun f => by
        unfold Traces.cInner
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero, zero_add,
          Sum.elim_inr]
        rw [hsum (fun i => star (zA i) * f (Sum.inr i)) fun i hi => by rw [hzA0 i hi, star_zero, zero_mul]]
        exact Finset.sum_congr rfl fun b _ => by rw [hzA]
      ext y; constructor
      · rintro ⟨f, rfl⟩; exact ⟨_, by rw [hin, hDn]⟩
      · rintro ⟨g, rfl⟩
        refine ⟨Sum.elim 0 fun i => if hi : i.1 ∈ st_sw.activeSet then g ⟨i.1, hi⟩ else 0, ?_⟩
        rw [hin, hDn]
        have : (fun b : {i // i ∈ st_sw.activeSet} => (Sum.elim (0 : {i // i ∈ st_in.activeSet} → ℂ)
            (fun i : {i // i ∈ st_in.activeSet} =>
              if hi : i.1 ∈ st_sw.activeSet then g ⟨i.1, hi⟩ else 0)
              (Sum.inr ⟨b.1, hS b.2⟩) : ℂ)) = g := funext fun b => by simp [b.2]
        rw [this]
    change sSup (dualSet _ _) = _
    rw [h1]
    exact dualForm_scale' _ z P.hq0 (activeDirichlet_smul_real st_sw)
  rw [hend] at hmain
  have hq := P.hq0
  have e1 : st_sw.activeInvForm z = P.q * (P.q⁻¹ * st_sw.activeInvForm z) := by field_simp
  constructor
  · rw [e1]; calc _ = P.q * ((1 + ε_L)⁻¹ * SweepCommit.dualForm D₀ (Sum.elim 0 zA)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmain.1 hq.le
  · rw [e1]; calc _ ≤ P.q * ((1 - ε_L)⁻¹ * SweepCommit.dualForm D₀ (Sum.elim 0 zA)) :=
          mul_le_mul_of_nonneg_left hmain.2 hq.le
      _ = _ := by ring

end

end Anderson3D.GapALegalForm
