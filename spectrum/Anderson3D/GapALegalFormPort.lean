import Anderson3D.GapALegalFormCap
import Anderson3D.GapALegalFormDual
import Anderson3D.GapALegalRowState

/-!
# Part A, O1 and O2: the port sequences of a real sweep

A `MassState` has two ports at a site of mass `1` (bit port of weight `w`, reserve port of weight
`q`) and one port (the reserve port) at a surviving site of any other mass. The port kernel is
`√μ_x √μ_y t K_xy` with the site kernel `K` of `GlobalStageState.activeK`.

* `portPhase`, `portEnergy`: the `PhaseSeq` and the `EnergySeq` of a sequence of mass states.
  Their laws hold by construction, from: surviving sites are only lost and mass `1` is only lost.
* `portK_entry`, `portForm_entry`: at the entering state these are the duplicated kernel and the
  duplicated comparison form.
* `portK_exit`, `portForm_exit`: at the end of the sweep they are the post-sweep kernel and `q`
  times the post-sweep Dirichlet form.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open AndersonTools TrialUpdates
open scoped Matrix

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Diagonal entry of the kernel gauge: `U` on coupled sites, `ℓ G` on auxiliary ones. -/
def massWd (M : MassState L) (i : Torus3D L) : ℂ :=
  if (M.site i).kind = .coupled then M.U i else ((M.site i).ℓ : ℂ) * M.res i i

/-- Comparison weight `p_i = Im r_i / |A_i|`. -/
def massP (M : MassState L) (i : Torus3D L) : ℝ := pSite (M.site i).rExact (M.A i)

/-- Site kernel at the entering clock. -/
def massK (M : MassState L) (x y : Torus3D L) : ℂ :=
  if x = y then (M.t : ℂ) * massWd M x ^ 2 else (M.t : ℂ) * M.A x * M.res x y ^ 2 * M.A y

variable {M : MassState L} {st : GlobalStageState L}

lemma massWd_eq (h : M.Matches st) {i : Torus3D L} (hi : i ∈ st.activeSet) :
    massWd M i = st.siteWdiag i := by
  obtain ⟨h1, -, h3, -⟩ := h.core i
  unfold massWd GlobalStageState.siteWdiag; rw [h1, h3, h.U_eq hi, h.res_eq]

lemma massP_eq (h : M.Matches st) {i : Torus3D L} (hi : i ∈ st.activeSet) : massP M i = st.siteP i := by
  unfold massP GlobalStageState.siteP; rw [h.A_eq hi, (h.core i).2.2.2]

/-- The kernel of a stage state with clock `κ M.t` is `κ` times the site kernel. -/
lemma activeK_eq (h : M.Matches st) {κ : ℝ} (hκ : st.t = κ * M.t) (i j : {i // i ∈ st.activeSet}) :
    st.activeK i j = (κ : ℂ) * massK M i.1 j.1 := by
  unfold GlobalStageState.activeK massK
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [massWd_eq h i.2, hκ]; push_cast; ring
  · have : i.1 ≠ j.1 := fun hc => hij (Subtype.ext hc)
    rw [ite_eq_right hij, ite_eq_right this, h.A_eq i.2, h.A_eq j.2, h.res_eq, hκ]; push_cast; ring

/-! ### Ports -/

variable {A₀ : Finset (Torus3D L)}

/-- Port weights. -/
def portMu (w q : ℝ) : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℝ := Sum.elim (fun _ => w) (fun _ => q)

/-- A port is alive: the reserve port at every surviving site, the bit port at mass `1`. -/
def PortOn (M : MassState L) : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → Prop :=
  Sum.elim (fun i => i.1 ∈ M.act ∧ M.mass i.1 = 1) (fun i => i.1 ∈ M.act)

open scoped Classical in
/-- Alive ports. -/
def portAlive (A₀ : Finset (Torus3D L)) (M : MassState L) : Finset ({i // i ∈ A₀} ⊕ {i // i ∈ A₀}) :=
  Finset.univ.filter (PortOn M)

lemma mem_portAlive {p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}} : p ∈ portAlive A₀ M ↔ PortOn M p := by
  simp [portAlive]

open scoped Classical in
/-- Port kernel, zero off the alive ports. -/
def portK (A₀ : Finset (Torus3D L)) (w q : ℝ) (M : MassState L) :
    Matrix ({i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ({i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ℂ :=
  Matrix.of fun p p' => if p ∈ portAlive A₀ M ∧ p' ∈ portAlive A₀ M then
    ((Real.sqrt (portMu w q p) : ℝ) : ℂ) * ((Real.sqrt (portMu w q p') : ℝ) : ℂ) *
      massK M (portSiteOf p) (portSiteOf p') else 0

/-- Port comparison weights `P = √μ p`. -/
def portP (A₀ : Finset (Torus3D L)) (w q : ℝ) (M : MassState L)
    (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) : ℝ := Real.sqrt (portMu w q p) * massP M (portSiteOf p)

/-- Modulus of the port kernel. -/
def portF (A₀ : Finset (Torus3D L)) (w q : ℝ) (M : MassState L) :
    Matrix ({i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ({i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ℝ :=
  Matrix.of fun p p' => ‖portK A₀ w q M p p'‖

/-- Port comparison form. -/
def portForm (A₀ : Finset (Torus3D L)) (w q : ℝ) (M : MassState L)
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) : ℝ :=
  portDirichlet (portP A₀ w q M) (portF A₀ w q M) f

lemma portK_supp (w q : ℝ) : SuppOn (portAlive A₀ M) (portK A₀ w q M) := fun p p' h => by
  by_contra hc; exact h (by simp only [portK, Matrix.of_apply, hc, ↓reduceIte])

lemma portF_supp {w q : ℝ} {p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}} (h : portF A₀ w q M p p' ≠ 0) :
    p ∈ portAlive A₀ M ∧ p' ∈ portAlive A₀ M :=
  portK_supp w q p p' fun h0 => h (by simp only [portF, Matrix.of_apply, h0, norm_zero])

lemma portF_nonneg (w q : ℝ) (p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) : 0 ≤ portF A₀ w q M p p' := by
  unfold portF; rw [Matrix.of_apply]; exact norm_nonneg _

lemma portForm_dep (w q : ℝ) : DepOn (portAlive A₀ M) (portForm A₀ w q M) := fun f g hfg => by
  unfold portForm portDirichlet
  refine congrArg _ (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_)
  by_cases h : portF A₀ w q M p p' = 0
  · rw [h]; simp
  · obtain ⟨h1, h2⟩ := portF_supp h
    rw [hfg p h1, hfg p' h2]

lemma portForm_nonneg {w q : ℝ} (hp : ∀ i ∈ M.act, 0 ≤ massP M i)
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) : 0 ≤ portForm A₀ w q M f := by
  unfold portForm portDirichlet
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun p' _ => ?_)
  by_cases h : portF A₀ w q M p p' = 0
  · rw [h]; simp
  · obtain ⟨h1, h2⟩ := portF_supp h
    have hact : ∀ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}, p ∈ portAlive A₀ M → portSiteOf p ∈ M.act := by
      rintro (i | i) hi
      · exact (mem_portAlive.mp hi).1
      · exact mem_portAlive.mp hi
    have h3 := mul_nonneg (Real.sqrt_nonneg (portMu w q p)) (hp _ (hact p h1))
    have h4 := mul_nonneg (Real.sqrt_nonneg (portMu w q p')) (hp _ (hact p' h2))
    exact mul_nonneg (mul_nonneg (mul_nonneg h3 h4) (portF_nonneg w q p p')) (sq_nonneg _)

/-! ### Entering state -/

lemma portAlive_entry (hact : ∀ i ∈ A₀, i ∈ M.act ∧ M.mass i = 1) (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) :
    p ∈ portAlive A₀ M := by
  rcases p with i | i
  · exact mem_portAlive.mpr (hact i.1 i.2)
  · exact mem_portAlive.mpr (hact i.1 i.2).1

/-- At the entering state the port kernel is the duplicated kernel. -/
theorem portK_entry {w q : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q) (h : M.Matches st)
    (hm : ∀ i ∈ st.activeSet, M.mass i = 1) (ht : st.t = M.t) :
    portK st.activeSet w q M = Replay.dupMat w q st.activeK := by
  have hall := portAlive_entry (A₀ := st.activeSet) (M := M)
    fun i hi => ⟨h.act_eq ▸ hi, hm i hi⟩
  have hK : ∀ i j, st.activeK i j = massK M i.1 j.1 := fun i j => by
    rw [activeK_eq h (κ := 1) (by rw [one_mul, ht])]; simp
  have e1 : ((Real.sqrt w : ℝ) : ℂ) * ((Real.sqrt w : ℝ) : ℂ) = (w : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hw
  have e2 : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hq
  have e3 : ((Real.sqrt w : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = ((Real.sqrt (w * q) : ℝ) : ℂ) := by
    rw [Real.sqrt_mul hw]; push_cast; ring
  ext p p'
  simp only [portK, Matrix.of_apply, hall, and_self, ↓reduceIte]
  rcases p with i | i <;> rcases p' with j | j <;>
    simp only [portMu, portSiteOf, Sum.elim_inl, Sum.elim_inr, Replay.dupMat, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, smul_eq_mul, hK]
  · rw [e1]
  · rw [e3]
  · rw [mul_comm ((Real.sqrt q : ℝ) : ℂ), e3]
  · rw [e2]

/-- At the entering state the port form is the two-port form. -/
theorem portForm_entry {w q : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q) (h : M.Matches st)
    (hm : ∀ i ∈ st.activeSet, M.mass i = 1) (ht : st.t = M.t) :
    portForm st.activeSet w q M = twoPortDirichlet w q (fun i => st.siteP i.1) st.activeF := by
  have h1 := portK_entry hw hq h hm ht
  funext f
  unfold portForm twoPortDirichlet
  congr 1
  · funext p; rcases p with i | i
    · simp only [portP, portMu, portSiteOf, Sum.elim_inl, massP_eq h i.2]
    · simp only [portP, portMu, portSiteOf, Sum.elim_inr, massP_eq h i.2]
  · funext p p'
    unfold portF
    rw [h1, Matrix.of_apply]
    rcases p with i | i <;> rcases p' with j | j <;>
      simp only [Replay.dupMat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hw, Real.norm_of_nonneg hq,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)] <;> rfl

/-! ### Post-sweep state -/

/-- At the end of the sweep every survivor has mass `≠ 1`: only the reserve ports are left. -/
theorem portAlive_exit (h : M.Matches st) (hS : st.activeSet ⊆ A₀) (hm : ∀ i ∈ st.activeSet, M.mass i ≠ 1)
    (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) :
    p ∈ portAlive A₀ M ↔ ∃ b : {i // i ∈ st.activeSet}, p = Sum.inr ⟨b.1, hS b.2⟩ := by
  rw [mem_portAlive]
  rcases p with i | i
  · constructor
    · rintro ⟨h1, h2⟩; exact absurd h2 (hm i.1 (h.act_eq ▸ h1))
    · rintro ⟨b, hb⟩; exact absurd hb (by simp)
  · constructor
    · intro h1; exact ⟨⟨i.1, h.act_eq ▸ h1⟩, rfl⟩
    · rintro ⟨b, hb⟩
      have : i.1 = b.1 := congrArg (fun x : {i // i ∈ A₀} => x.1) (Sum.inr_injective hb)
      change i.1 ∈ M.act; rw [this, h.act_eq]; exact b.2

/-- The port kernel at the end of the sweep is the post-sweep kernel. -/
theorem portK_exit {w q : ℝ} (hq : 0 ≤ q) (h : M.Matches st) (hS : st.activeSet ⊆ A₀)
    (hm : ∀ i ∈ st.activeSet, M.mass i ≠ 1) (ht : st.t = q * M.t) (i j : {i // i ∈ st.activeSet}) :
    portK A₀ w q M (Sum.inr ⟨i.1, hS i.2⟩) (Sum.inr ⟨j.1, hS j.2⟩) = st.activeK i j := by
  have e2 : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hq
  have hall : ∀ i : {i // i ∈ st.activeSet}, (Sum.inr ⟨i.1, hS i.2⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ∈
      portAlive A₀ M := fun i => (portAlive_exit h hS hm _).mpr ⟨i, rfl⟩
  simp only [portK, Matrix.of_apply, hall, and_self, ↓reduceIte, portMu, portSiteOf, Sum.elim_inr]
  rw [e2, activeK_eq h ht]

/-- The port form at the end of the sweep is `q` times the post-sweep Dirichlet form. -/
theorem portForm_exit {w q : ℝ} (hq : 0 ≤ q) (h : M.Matches st) (hS : st.activeSet ⊆ A₀)
    (hm : ∀ i ∈ st.activeSet, M.mass i ≠ 1) (ht : st.t = q * M.t)
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) :
    portForm A₀ w q M f = q * st.activeDirichlet fun b => f (Sum.inr ⟨b.1, hS b.2⟩) := by
  let ι : {i // i ∈ st.activeSet} → {i // i ∈ A₀} ⊕ {i // i ∈ A₀} := fun b => Sum.inr ⟨b.1, hS b.2⟩
  have hι : Function.Injective ι := fun a b hab =>
    Subtype.ext (congrArg (fun x : {i // i ∈ A₀} => x.1) (Sum.inr_injective hab))
  have hsum : ∀ g : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℝ, (∀ p ∉ portAlive A₀ M, g p = 0) →
      ∑ p, g p = ∑ b, g (ι b) := fun g hg => by
    rw [← Finset.sum_image (s := Finset.univ) (f := g) fun a _ b _ hab => hι hab]
    refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => hg p fun hmem => hp ?_).symm
    obtain ⟨b, rfl⟩ := (portAlive_exit h hS hm p).mp hmem
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
  have hz : ∀ p p', (p ∉ portAlive A₀ M ∨ p' ∉ portAlive A₀ M) → portF A₀ w q M p p' = 0 :=
    fun p p' hpp => by
      by_contra hc
      obtain ⟨h1, h2⟩ := portF_supp hc
      rcases hpp with h3 | h3
      · exact h3 h1
      · exact h3 h2
  unfold portForm GlobalStageState.activeDirichlet portDirichlet
  rw [hsum _ fun p hp => Finset.sum_eq_zero fun p' _ => by rw [hz p p' (Or.inl hp)]; ring]
  rw [mul_left_comm]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hsum _ fun p' hp' => by rw [hz _ p' (Or.inr hp')]; ring, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  have h1 : ∀ b, portP A₀ w q M (ι b) = Real.sqrt q * st.siteP b.1 := fun b => by
    simp only [portP, portMu, portSiteOf, ι, Sum.elim_inr, massP_eq h b.2]
  have h3 : portF A₀ w q M (ι b) (ι b') = ‖st.activeK b b'‖ := by
    unfold portF; rw [Matrix.of_apply, portK_exit hq h hS hm ht]
  rw [h1, h1, h3]
  have h2 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq
  unfold GlobalStageState.activeF
  calc _ = (Real.sqrt q * Real.sqrt q) * (st.siteP b.1 * st.siteP b'.1 * ‖st.activeK b b'‖ *
        ‖f (ι b) - f (ι b')‖ ^ 2) := by ring
    _ = _ := by rw [h2]

/-! ### The two sequences -/

open scoped Classical in
/-- Conversion factor of a step: `A' / A` on both ports of a two-port site if no port is deleted. -/
def portC (A₀ : Finset (Torus3D L)) (M M' : MassState L) (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) : ℂ :=
  if portAlive A₀ M' = portAlive A₀ M ∧ portSiteOf p ∈ M.act ∧ M.mass (portSiteOf p) = 1 then
    M'.A (portSiteOf p) / M.A (portSiteOf p) else 1

/-- Kernel sequence of a sweep. -/
def portPhase (A₀ : Finset (Torus3D L)) (w q : ℝ) (n : ℕ) (M : ℕ → MassState L) :
    PhaseSeq ({i // i ∈ A₀} ⊕ {i // i ∈ A₀}) where
  n := n
  S := fun k => portAlive A₀ (M k)
  K := fun k => portK A₀ w q (M k)
  c := fun k => portC A₀ (M k) (M (k + 1))

/-- Comparison-form sequence of a sweep. -/
def portEnergy (A₀ : Finset (Torus3D L)) (w q : ℝ) (n : ℕ) (M : ℕ → MassState L) :
    EnergySeq ({i // i ∈ A₀} ⊕ {i // i ∈ A₀}) where
  n := n
  S := fun k => portAlive A₀ (M k)
  D := fun k => portForm A₀ w q (M k)

/-- Structure of a sweep, as executed: it starts with two ports at every site of `A₀`, sites are
only lost, and a site of mass `≠ 1` never returns to mass `1`. -/
structure MassPath (A₀ : Finset (Torus3D L)) (n : ℕ) (M : ℕ → MassState L) : Prop where
  start : ∀ i ∈ A₀, i ∈ (M 0).act ∧ (M 0).mass i = 1
  act_anti : ∀ k < n, (M (k + 1)).act ⊆ (M k).act
  mass_anti : ∀ k < n, ∀ i ∈ (M (k + 1)).act, (M (k + 1)).mass i = 1 → (M k).mass i = 1

variable {n : ℕ} {Ms : ℕ → MassState L}

lemma MassPath.anti (h : MassPath A₀ n Ms) (k : ℕ) (hk : k < n) :
    portAlive A₀ (Ms (k + 1)) ⊆ portAlive A₀ (Ms k) := fun p hp => by
  rw [mem_portAlive] at hp ⊢
  rcases p with i | i
  · exact ⟨h.act_anti k hk hp.1, h.mass_anti k hk i.1 hp.1 hp.2⟩
  · exact h.act_anti k hk hp

theorem portPhase_laws (w q : ℝ) (h : MassPath A₀ n Ms) (hA : ∀ k ≤ n, ∀ i ∈ (Ms k).act, (Ms k).A i ≠ 0) :
    (portPhase A₀ w q n Ms).Laws where
  start := portAlive_entry h.start
  anti := h.anti
  c_ne := fun k hk p => by
    change portC A₀ (Ms k) (Ms (k + 1)) p ≠ 0
    unfold portC
    split_ifs with hc
    · refine div_ne_zero (hA (k + 1) hk _ ?_) (hA k (Nat.le_of_lt hk) _ hc.2.1)
      have hmem : portSiteOf p ∈ A₀ := by rcases p with i | i <;> exact i.2
      have h1 : (Sum.inr ⟨portSiteOf p, hmem⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ∈
          portAlive A₀ (Ms k) := mem_portAlive.mpr hc.2.1
      exact mem_portAlive.mp (hc.1.symm ▸ h1)
    · exact one_ne_zero
  c_off := fun k _ p hp => by
    change portC A₀ (Ms k) (Ms (k + 1)) p = 1
    unfold portC
    refine ite_eq_right fun hc => hp ?_
    change p ∈ portAlive A₀ (Ms k)
    rw [mem_portAlive]
    rcases p with i | i
    · exact hc.2
    · exact hc.2.1
  c_del := fun k _ hS => by
    funext p
    change portC A₀ (Ms k) (Ms (k + 1)) p = 1
    exact ite_eq_right fun hc => hS hc.1

theorem portEnergy_laws (w q : ℝ) (h : MassPath A₀ n Ms) (hp : ∀ k ≤ n, ∀ i ∈ (Ms k).act, 0 ≤ massP (Ms k) i) :
    (portEnergy A₀ w q n Ms).Laws where
  start := portAlive_entry h.start
  anti := h.anti
  dep := fun _ _ => portForm_dep w q
  nonneg := fun k hk => portForm_nonneg (hp k hk)

end

end Anderson3D.GapALegalForm
