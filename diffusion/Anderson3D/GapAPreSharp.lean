import Anderson3D.GapAPreGlobal
import Anderson3D.GapAPreSharpFix

/-!
# Part A, prefix legality: `SharpFull` from the global port form

The two-port set of `hSharp_full` gives a processed or untouched site outside the remaining slots one
port of weight `m_i`; the global port form of a sweep keeps two ports of weights `w`, `q` at a site of
mass one. A potential with equal values on the two ports has the same energy in both descriptions
(`collapse_form`), and a charge `z` split as `(w z, q z)` has the same diagonal term.
`sharpFull_of_path`: `SharpFull` at a tile state which is the end of a path of steps.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.GapALegalForm Anderson3D.GapAJoin
open AndersonTools TrialUpdates

noncomputable section

section Abstract

variable {X : Type*} [DecidableEq X] {A S : Finset X}

lemma sum_pad {M : Type*} [AddCommMonoid M] (hS : S ⊆ A) (F : {i // i ∈ S} → M) :
    ∑ i : {i // i ∈ A}, (if h : i.1 ∈ S then F ⟨i.1, h⟩ else 0) = ∑ b, F b := by
  have hinj : Function.Injective fun b : {i // i ∈ S} => (⟨b.1, hS b.2⟩ : {i // i ∈ A}) :=
    fun a b hab => Subtype.ext (congrArg (fun i : {i // i ∈ A} => i.1) hab)
  have h1 : ∑ b, F b = ∑ b : {i // i ∈ S}, (fun i : {i // i ∈ A} =>
      if h : i.1 ∈ S then F ⟨i.1, h⟩ else 0) ⟨b.1, hS b.2⟩ :=
    Finset.sum_congr rfl fun b _ => by simp [b.2]
  rw [h1, ← Finset.sum_image (s := Finset.univ) (f := fun i : {i // i ∈ A} =>
      if h : i.1 ∈ S then F ⟨i.1, h⟩ else 0) fun a _ b _ hab => hinj hab]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
  refine dite_eq_right fun hmem => hi ?_
  exact Finset.mem_image.mpr ⟨⟨i.1, hmem⟩, Finset.mem_univ _, rfl⟩

/-- Site of a port. -/
def pS {B : Finset X} : {i // i ∈ B} ⊕ {i // i ∈ B} → X := Sum.elim (fun i => i.1) fun i => i.1

variable {ν : {i // i ∈ A} ⊕ {i // i ∈ A} → ℝ} {G : {i // i ∈ A} ⊕ {i // i ∈ A} → ℂ}
  {b g : {i // i ∈ S} ⊕ {i // i ∈ S} → ℝ}

/-- One variable: port sums agree if they agree at every site. -/
lemma collapse_sum (hS : S ⊆ A)
    (h : ∀ (i : {i // i ∈ A}) (φ : ℂ → ℝ), ν (.inl i) * φ (G (.inl i)) + ν (.inr i) * φ (G (.inr i)) =
      if hi : i.1 ∈ S then b (.inl ⟨i.1, hi⟩) * φ (g (.inl ⟨i.1, hi⟩)) +
        b (.inr ⟨i.1, hi⟩) * φ (g (.inr ⟨i.1, hi⟩)) else 0) (Φ : X → ℂ → ℝ) :
    ∑ p, ν p * Φ (pS p) (G p) = ∑ u, b u * Φ (pS u) (g u) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← sum_pad hS fun u => b (.inl u) * Φ (pS (B := S) (.inl u)) (g (.inl u)) +
      b (.inr u) * Φ (pS (B := S) (.inr u)) (g (.inr u))]
  exact Finset.sum_congr rfl fun i _ => h i (Φ i.1)

/-- **The two descriptions have the same energy.** -/
theorem collapse_form (hS : S ⊆ A)
    (h : ∀ (i : {i // i ∈ A}) (φ : ℂ → ℝ), ν (.inl i) * φ (G (.inl i)) + ν (.inr i) * φ (G (.inr i)) =
      if hi : i.1 ∈ S then b (.inl ⟨i.1, hi⟩) * φ (g (.inl ⟨i.1, hi⟩)) +
        b (.inr ⟨i.1, hi⟩) * φ (g (.inr ⟨i.1, hi⟩)) else 0) (κ : X → X → ℝ) :
    ∑ p, ∑ p', ν p * ν p' * κ (pS p) (pS p') * ‖G p - G p'‖ ^ 2 =
      ∑ u, ∑ v, b u * b v * κ (pS u) (pS v) * (g u - g v) ^ 2 := by
  have h1 : ∀ x c, ∑ p', ν p' * (κ x (pS p') * ‖c - G p'‖ ^ 2) =
      ∑ v, b v * (κ x (pS v) * ‖c - (g v : ℂ)‖ ^ 2) := fun x c =>
    collapse_sum hS h fun y d => κ x y * ‖c - d‖ ^ 2
  have h2 := collapse_sum hS h fun x c => ∑ v, b v * (κ x (pS v) * ‖c - (g v : ℂ)‖ ^ 2)
  calc _ = ∑ p, ν p * ∑ v, b v * (κ (pS p) (pS v) * ‖G p - (g v : ℂ)‖ ^ 2) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p' _ => by ring
    _ = _ := h2
    _ = _ := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring

end Abstract

section Tile

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {A₀ : Finset (Torus3D H.L)}

/-- The port form through the site kernel. -/
lemma portForm_site (M : MassState H.L) (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) :
    portForm A₀ P.w P.q M f = (1 / 2 : ℝ) * ∑ p, ∑ p',
      (if p ∈ portAlive A₀ M then portMu P.w P.q p else 0) *
      (if p' ∈ portAlive A₀ M then portMu P.w P.q p' else 0) *
      (massP M (pS p) * massP M (pS p') * ‖siteK M (pS p) (pS p')‖) * ‖f p - f p'‖ ^ 2 := by
  have hmu : ∀ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}, 0 ≤ portMu P.w P.q p := portMu_nn P.hw_pos.le P.hq0.le
  have hs : ∀ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}, portSiteOf p = pS p := fun p => by cases p <;> rfl
  unfold portForm portDirichlet
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
  congr 1
  unfold portF GapALegalForm.portP
  rw [Matrix.of_apply]
  by_cases hp : p ∈ portAlive A₀ M
  · by_cases hp' : p' ∈ portAlive A₀ M
    · have hk : siteK M (pS p) (pS p') = massK M (pS p) (pS p') := by
        unfold siteK; rw [Matrix.of_apply, ite_eq_left ⟨hs p ▸ alive_act hp, hs p' ▸ alive_act hp'⟩]
      unfold portK
      rw [Matrix.of_apply, ite_eq_left ⟨hp, hp'⟩, ite_eq_left hp, ite_eq_left hp', hs, hs, hk, norm_mul,
        norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h1 := Real.mul_self_sqrt (hmu p)
      have h2 := Real.mul_self_sqrt (hmu p')
      calc _ = (Real.sqrt (portMu P.w P.q p) * Real.sqrt (portMu P.w P.q p)) *
            (Real.sqrt (portMu P.w P.q p') * Real.sqrt (portMu P.w P.q p')) *
            (massP M (pS p) * massP M (pS p') * ‖massK M (pS p) (pS p')‖) := by ring
        _ = _ := by rw [h1, h2]
    · have : portK A₀ P.w P.q M p p' = 0 := by
        by_contra h; exact hp' (portK_supp P.w P.q p p' h).2
      rw [this, ite_eq_right hp']; simp
  · have : portK A₀ P.w P.q M p p' = 0 := by
      by_contra h; exact hp (portK_supp P.w P.q p p' h).1
    rw [this, ite_eq_right hp]; simp

variable {st : TileExecState P H T}

lemma massP_exec {x : Torus3D H.L} (hx : x ∈ st.curSt.activeSet) :
    massP (ofExec T st) x = pSite (st.curSt.site x).rExact (tileSiteA T st x) := by
  unfold massP; rw [ofExec_A hx]; rfl

/-- **`SharpFull` from the dual bound of the global port form.** `D`: constant of the diagonal term,
`C`: constant of the lattice term. -/
theorem sharpFull_of_global {C_pre D C : ℝ} (hX : ExecOK T st) (hsub : st.curSt.activeSet ⊆ A₀)
    (hone : ∀ x ∈ st.remSlots, x ∈ st.curSt.activeSet → st.portMass x = 1)
    (htwo : ∀ x ∈ st.curSt.activeSet, st.portMass x = 1 ∨ st.portMass x = P.q)
    (hpos : ∀ x ∈ st.curSt.activeSet, 0 < massP (ofExec T st) x)
    (hD : D ≤ 1 + C_pre * T.t ^ Freedman.kPar) (hC : C ≤ C_pre * T.t)
    (hglob : ∀ z : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ, (∀ p ∉ portAlive A₀ (ofExec T st), z p = 0) →
      ∑ p, z p = 0 → ∀ f, 2 * (Traces.cInner z f).re - portForm A₀ P.w P.q (ofExec T st) f ≤
        D * (∑ p, (portMu P.w P.q p)⁻¹ * ((massP (ofExec T st) (portSiteOf p))⁻¹ ^ 2 * ‖z p‖ ^ 2)) +
          C * torusInvLap H.L (pushZ z)) :
    SharpFull T C_pre st := by
  unfold SharpFull
  intro Ω b2 p_site P2 F2 A2 z hz hneut z_push
  have hw := P.hw_pos
  have hq := P.hq0
  have hwq := P.hwq
  have hq1 : P.q ≠ 1 := P.hq_lt1.ne
  set M := ofExec T st with hM
  have hact : M.act = st.curSt.activeSet := ofAcc_act _ _ _
  have hmass : ∀ x ∈ st.curSt.activeSet, M.mass x = st.portMass x := fun x hx => ite_eq_left hx
  have hps : ∀ u : Ω, p_site u = massP M u.1 := fun u => (massP_exec u.2).symm
  have hpp : ∀ u : Ω, 0 < p_site u := fun u => by rw [hps]; exact hpos u.1 u.2
  -- the ports of weight zero carry no charge
  have hz0 : ∀ u : Ω, u.1 ∉ st.remSlots → z (.inl u) = 0 := fun u hu => hz _ (by simp [P2, b2, hu])
  let Z : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ := Sum.elim
    (fun i => if h : i.1 ∈ st.curSt.activeSet then
      (if i.1 ∈ st.remSlots then z (.inl ⟨i.1, h⟩) else
        if st.portMass i.1 = 1 then (P.w : ℂ) * z (.inr ⟨i.1, h⟩) else 0) else 0)
    (fun i => if h : i.1 ∈ st.curSt.activeSet then
      (if i.1 ∈ st.remSlots then z (.inr ⟨i.1, h⟩) else
        if st.portMass i.1 = 1 then (P.q : ℂ) * z (.inr ⟨i.1, h⟩) else z (.inr ⟨i.1, h⟩)) else 0)
  have hZsum : ∀ i : {i // i ∈ A₀}, Z (.inl i) + Z (.inr i) =
      if h : i.1 ∈ st.curSt.activeSet then z (.inl ⟨i.1, h⟩) + z (.inr ⟨i.1, h⟩) else 0 := by
    intro i
    by_cases h : i.1 ∈ st.curSt.activeSet
    · by_cases hr : i.1 ∈ st.remSlots
      · simp [Z, h, hr]
      · have h0 := hz0 ⟨i.1, h⟩ hr
        by_cases h1 : st.portMass i.1 = 1
        · have hwc : (P.w : ℂ) + P.q = 1 := by exact_mod_cast hwq
          simp only [Z, Sum.elim_inl, Sum.elim_inr, h, hr, h1, ↓reduceDIte, ↓reduceIte, h0]
          rw [← add_mul, hwc, one_mul, zero_add]
        · simp [Z, h, hr, h1, h0]
    · simp [Z, h]
  have hZalive : ∀ p ∉ portAlive A₀ M, Z p = 0 := by
    rintro (i | i) hp
    · have hp' : ¬ (i.1 ∈ M.act ∧ M.mass i.1 = 1) := fun h => hp (mem_portAlive.2 h)
      by_cases h : i.1 ∈ st.curSt.activeSet
      · have hm1 : st.portMass i.1 ≠ 1 := fun h1 => hp' ⟨hact ▸ h, by rw [hmass _ h]; exact h1⟩
        have hr : i.1 ∉ st.remSlots := fun hr => hm1 (hone _ hr h)
        simp [Z, h, hr, hm1]
      · simp [Z, h]
    · have hp' : i.1 ∉ M.act := fun h => hp (mem_portAlive.2 h)
      have h : i.1 ∉ st.curSt.activeSet := hact ▸ hp'
      simp [Z, h]
  have hZneut : ∑ p, Z p = 0 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hZsum i,
      sum_pad hsub fun u => z (.inl u) + z (.inr u), Finset.sum_add_distrib, ← Fintype.sum_sum_type]
    exact hneut
  have hZpush : pushZ Z = z_push := by
    funext x
    by_cases h0 : x ∈ A₀
    · have := hZsum ⟨x, h0⟩
      simp only [pushZ, h0, ↓reduceDIte, z_push]; exact this
    · have h1 : x ∉ st.curSt.activeSet := fun h => h0 (hsub h)
      simp [pushZ, h0, h1, z_push]
  -- the diagonal terms agree
  have hdiag : ∑ p, (portMu P.w P.q p)⁻¹ * ((massP M (portSiteOf p))⁻¹ ^ 2 * ‖Z p‖ ^ 2) =
      ∑ a : Ω ⊕ Ω, if P2 a = 0 then 0 else (P2 a)⁻¹ ^ 2 * ‖z a‖ ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← sum_pad hsub fun u : Ω => (if P2 (.inl u) = 0 then 0 else (P2 (.inl u))⁻¹ ^ 2 * ‖z (.inl u)‖ ^ 2) +
        (if P2 (.inr u) = 0 then 0 else (P2 (.inr u))⁻¹ ^ 2 * ‖z (.inr u)‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change P.w⁻¹ * ((massP M i.1)⁻¹ ^ 2 * ‖Z (.inl i)‖ ^ 2) +
      P.q⁻¹ * ((massP M i.1)⁻¹ ^ 2 * ‖Z (.inr i)‖ ^ 2) = _
    by_cases h : i.1 ∈ st.curSt.activeSet
    · rw [dite_eq_left h]
      have hπ := (hpp ⟨i.1, h⟩).ne'
      have hπ' : massP M i.1 = p_site ⟨i.1, h⟩ := (hps ⟨i.1, h⟩).symm
      have hsqw := (Real.sqrt_pos.2 hw).ne'
      have hsqq := (Real.sqrt_pos.2 hq).ne'
      have hinv : ∀ c : ℝ, 0 < c → (Real.sqrt c * p_site ⟨i.1, h⟩)⁻¹ ^ 2 = c⁻¹ * (p_site ⟨i.1, h⟩)⁻¹ ^ 2 := by
        intro c hc
        rw [mul_inv, mul_pow, inv_pow (Real.sqrt c), Real.sq_sqrt hc.le]
      rw [hπ']
      by_cases hr : i.1 ∈ st.remSlots
      · have e1 : P2 (.inl ⟨i.1, h⟩) = Real.sqrt P.w * p_site ⟨i.1, h⟩ := by simp [P2, b2, hr]
        have e2 : P2 (.inr ⟨i.1, h⟩) = Real.sqrt P.q * p_site ⟨i.1, h⟩ := by simp [P2, b2, hr]
        have e3 : Z (.inl i) = z (.inl ⟨i.1, h⟩) := by simp [Z, h, hr]
        have e4 : Z (.inr i) = z (.inr ⟨i.1, h⟩) := by simp [Z, h, hr]
        rw [e1, e2, e3, e4, ite_eq_right (mul_ne_zero hsqw hπ), ite_eq_right (mul_ne_zero hsqq hπ),
          hinv _ hw, hinv _ hq]
        ring
      · have e1 : P2 (.inl ⟨i.1, h⟩) = 0 := by simp [P2, b2, hr]
        have e2 : P2 (.inr ⟨i.1, h⟩) = Real.sqrt (st.portMass i.1) * p_site ⟨i.1, h⟩ := by
          simp [P2, b2, hr]
        rw [e1, ite_eq_left rfl, e2, zero_add]
        by_cases h1 : st.portMass i.1 = 1
        · have e3 : Z (.inl i) = (P.w : ℂ) * z (.inr ⟨i.1, h⟩) := by simp [Z, h, hr, h1]
          have e4 : Z (.inr i) = (P.q : ℂ) * z (.inr ⟨i.1, h⟩) := by simp [Z, h, hr, h1]
          rw [e3, e4, h1, Real.sqrt_one, one_mul, ite_eq_right hπ, norm_mul, norm_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_of_nonneg hw.le, Real.norm_of_nonneg hq.le]
          have hw' : P.w = 1 - P.q := by linarith
          calc _ = (P.w⁻¹ * P.w * P.w + P.q⁻¹ * P.q * P.q) *
                ((p_site ⟨i.1, h⟩)⁻¹ ^ 2 * ‖z (.inr ⟨i.1, h⟩)‖ ^ 2) := by ring
            _ = _ := by rw [inv_mul_cancel₀ hw.ne', inv_mul_cancel₀ hq.ne', one_mul, one_mul, hwq, one_mul]
        · have hmq := (htwo i.1 h).resolve_left h1
          have e3 : Z (.inl i) = 0 := by simp [Z, h, hr, h1]
          have e4 : Z (.inr i) = z (.inr ⟨i.1, h⟩) := by simp [Z, h, hr, h1]
          rw [e3, e4, hmq, ite_eq_right (mul_ne_zero hsqq hπ), hinv _ hq]
          simp; ring
    · rw [dite_eq_right h]
      have e3 : Z (.inl i) = 0 := by simp [Z, h]
      have e4 : Z (.inr i) = 0 := by simp [Z, h]
      rw [e3, e4]; simp
  refine ⟨D * (∑ p, (portMu P.w P.q p)⁻¹ * ((massP M (portSiteOf p))⁻¹ ^ 2 * ‖Z p‖ ^ 2)) +
    C * torusInvLap H.L (pushZ Z), fun g => ?_, ?_⟩
  · -- the potential on the global ports
    let G : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ := Sum.elim
      (fun i => if h : i.1 ∈ st.curSt.activeSet then
        ((if i.1 ∈ st.remSlots then g (.inl ⟨i.1, h⟩) else g (.inr ⟨i.1, h⟩) : ℝ) : ℂ) else 0)
      (fun i => if h : i.1 ∈ st.curSt.activeSet then ((g (.inr ⟨i.1, h⟩) : ℝ) : ℂ) else 0)
    have h1 := hglob Z hZalive hZneut G
    have h2 : (Traces.cInner Z G).re = ∑ a, (z a).re * g a := by
      unfold Traces.cInner
      rw [Complex.re_sum, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib,
        ← sum_pad hsub fun u => (z (.inl u)).re * g (.inl u) + (z (.inr u)).re * g (.inr u)]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.1 ∈ st.curSt.activeSet
      · rw [dite_eq_left h]
        by_cases hr : i.1 ∈ st.remSlots
        · simp [Z, G, h, hr]
        · have h0 := hz0 ⟨i.1, h⟩ hr
          by_cases hm1 : st.portMass i.1 = 1
          · have hw' : P.w = 1 - P.q := by linarith
            simp only [Z, G, Sum.elim_inl, Sum.elim_inr, h, hr, hm1, ↓reduceDIte, ↓reduceIte, h0,
              star_mul', Complex.star_def, Complex.conj_ofReal, Complex.zero_re, zero_mul, zero_add]
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
              Complex.mul_im, Complex.conj_im]
            rw [hw']; ring
          · simp [Z, G, h, hr, hm1, h0]
      · simp [Z, G, h]
    have h3 : portForm A₀ P.w P.q M G = Replay.dirichletForm A2 g := by
      rw [portForm_site]
      unfold Replay.dirichletForm
      congr 1
      have h4 := collapse_form (ν := fun p => if p ∈ portAlive A₀ M then portMu P.w P.q p else 0)
        (G := G) (b := b2) (g := g) hsub (fun i φ => ?_)
        fun x y => massP M x * massP M y * ‖siteK M x y‖
      · rw [h4]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        congr 1
        have hb : ∀ a, 0 ≤ b2 a := by
          rintro (a | a)
          · change 0 ≤ if a.1 ∈ st.remSlots then P.w else 0
            split_ifs <;> [exact hw.le; exact le_rfl]
          · change 0 ≤ if a.1 ∈ st.remSlots then P.q else st.portMass a.1
            split_ifs
            · exact hq.le
            · rcases htwo a.1 a.2 with h | h <;> rw [h] <;> [exact zero_le_one; exact hq.le]
        have hsu : ∀ a : Ω ⊕ Ω, pS a = (Sum.elim id id a : Ω).1 := fun a => by cases a <;> rfl
        have hk : ‖siteK M (pS u) (pS v)‖ =
            ‖tilePhysH T st (Sum.elim id id u : Ω).1 (Sum.elim id id v : Ω).1‖ ^ 2 := by
          rw [hsu, hsu, ← physH_sq hX, norm_pow]
        have hu := Real.mul_self_sqrt (hb u)
        have hv := Real.mul_self_sqrt (hb v)
        have hpu : massP M (pS u) = p_site (Sum.elim id id u) := by rw [hsu, hps]
        have hpv : massP M (pS v) = p_site (Sum.elim id id v) := by rw [hsu, hps]
        rw [hk, hpu, hpv]
        change _ = Real.sqrt (b2 u) * p_site (Sum.elim id id u) * (Real.sqrt (b2 u) * Real.sqrt (b2 v) *
          ‖tilePhysH T st (Sum.elim id id u : Ω).1 (Sum.elim id id v : Ω).1‖ ^ 2) *
            (Real.sqrt (b2 v) * p_site (Sum.elim id id v))
        calc _ = (Real.sqrt (b2 u) * Real.sqrt (b2 u)) * (Real.sqrt (b2 v) * Real.sqrt (b2 v)) *
              (p_site (Sum.elim id id u) * p_site (Sum.elim id id v) *
                ‖tilePhysH T st (Sum.elim id id u : Ω).1 (Sum.elim id id v : Ω).1‖ ^ 2) := by rw [hu, hv]
          _ = _ := by ring
      · by_cases h : i.1 ∈ st.curSt.activeSet
        · have ha2 : (Sum.inr i : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ∈ portAlive A₀ M :=
            mem_portAlive.2 (hact ▸ h : i.1 ∈ M.act)
          rw [dite_eq_left h, ite_eq_left ha2]
          by_cases hm1 : st.portMass i.1 = 1
          · have ha1 : (Sum.inl i : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ∈ portAlive A₀ M :=
              mem_portAlive.2 ⟨hact ▸ h, (hmass _ h).trans hm1⟩
            rw [ite_eq_left ha1]
            change P.w * _ + P.q * _ = _
            by_cases hr : i.1 ∈ st.remSlots
            · simp [G, b2, h, hr]
            · simp only [G, b2, Sum.elim_inl, Sum.elim_inr, h, hr, ↓reduceDIte, ↓reduceIte, hm1]
              rw [← add_mul, hwq, zero_mul, zero_add]
          · have ha1 : (Sum.inl i : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ∉ portAlive A₀ M := fun h' =>
              hm1 ((hmass _ h).symm.trans (mem_portAlive.1 h').2)
            have hr : i.1 ∉ st.remSlots := fun hr => hm1 (hone _ hr h)
            rw [ite_eq_right ha1]
            change _ + P.q * _ = _
            simp only [G, b2, Sum.elim_inr, h, hr, ↓reduceDIte, ↓reduceIte, (htwo _ h).resolve_left hm1]
            ring
        · have ha1 : (Sum.inl i : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ∉ portAlive A₀ M := fun h' =>
            h (hact ▸ (mem_portAlive.1 h').1)
          have ha2 : (Sum.inr i : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ∉ portAlive A₀ M := fun h' =>
            h (hact ▸ mem_portAlive.1 h')
          rw [dite_eq_right h, ite_eq_right ha1, ite_eq_right ha2, zero_mul, zero_mul, add_zero]
    rw [h2, h3] at h1
    exact h1
  · rw [hdiag, hZpush]
    have h1 : 0 ≤ ∑ a : Ω ⊕ Ω, if P2 a = 0 then 0 else (P2 a)⁻¹ ^ 2 * ‖z a‖ ^ 2 :=
      Finset.sum_nonneg fun a _ => by split_ifs <;> positivity
    exact add_le_add (mul_le_mul_of_nonneg_right hD h1)
      (mul_le_mul_of_nonneg_right hC (GapALegal.invLap_nonneg _ _))

end Tile

end

end Anderson3D.OrdinaryTile.GapAPre
