import Anderson3D.GapALegalFormPort

/-!
# Part A, O1 and O2 on the real sweep

Inputs are the sequence of mass states of the sweep (`MassPath`, entering and post-sweep state
matched), the conversion data, and the per-tile record bounds of the two channels.

* `portPhase_pivots`: deletion pivots are invertible at every step, from record bounds of the tile
  prefixes (no separate hypothesis).
* `hB_pre_of_sweep`: shifted cap of the post-sweep state with fixed room `capGain w ρ`.
* `hX_rel_of_mass`: the two-port comparison `hX_rel`.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open AndersonTools TrialUpdates
open scoped Matrix

noncomputable section

section Abstract

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

namespace PhaseSeq

variable (Q : PhaseSeq Ω)

/-- The first `m` steps. -/
def trunc (m : ℕ) : PhaseSeq Ω := { Q with n := m }

omit [Fintype Ω] in
lemma trunc_stepRec (m k : ℕ) : (Q.trunc m).stepRec k = Q.stepRec k := rfl

lemma trunc_errFrom (m b j : ℕ) : (Q.trunc m).errFrom b j = Q.errFrom b j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [errFrom, ih, trunc_stepRec]; rfl

omit [Fintype Ω] [DecidableEq Ω] in
lemma trunc_cumFrom (m b j : ℕ) : (Q.trunc m).cumFrom b j = Q.cumFrom b j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [cumFrom, ih]; rfl

/-- Record bounds at every prefix of every tile (accepted tests control all their prefixes). -/
structure PrefixRecords (N : ℕ) (bd : ℕ → ℕ) (Qa : ℕ → Finset Ω) (ε_J : ℝ) (F : ℕ → Ω → Ω → ℝ) (δ : ℝ) : Prop where
  bd_zero : bd 0 = 0
  bd_mono : Monotone bd
  bd_last : bd N = Q.n
  far : FarSum N F δ
  split : ∀ a < N, ∀ j ≤ bd (a + 1) - bd a, ∃ Jl Jf : Matrix Ω Ω ℂ, Q.errFrom (bd a) j = Jl + Jf ∧
    SuppOn (Qa a) Jl ∧ Traces.OpNormLe Jl ε_J ∧ ∀ p q, ‖Jf p q‖ ≤ F a p q

variable {Q} {N : ℕ} {bd : ℕ → ℕ} {Qa : ℕ → Finset Ω} {ε_J : ℝ} {F : ℕ → Ω → Ω → ℝ} {δ : ℝ}

lemma PrefixRecords.trunc (h : Q.PrefixRecords N bd Qa ε_J F δ) (hε : 0 ≤ ε_J)
    {m : ℕ} (hm : m ≤ Q.n) : (Q.trunc m).TileRecords N (fun a => min (bd a) m) Qa ε_J F δ where
  bd_zero := by simp [h.bd_zero]
  bd_mono := fun a b hab => min_le_min_right m (h.bd_mono hab)
  bd_last := by change min (bd N) m = m; rw [h.bd_last]; exact min_eq_right hm
  far := h.far
  split := fun a ha => by
    simp only [trunc_errFrom]
    by_cases hc : bd a ≤ m
    · obtain ⟨Jl, Jf, h1, h2⟩ := h.split a ha (min (bd (a + 1)) m - min (bd a) m) (by
        have := h.bd_mono (Nat.le_succ a); have := Nat.succ_eq_add_one a; omega)
      refine ⟨Jl, Jf, ?_, h2⟩
      rw [← h1]; congr 1; exact min_eq_left hc
    · refine ⟨0, 0, ?_, fun i j hij => absurd rfl hij, ?_, ?_⟩
      · have : min (bd (a + 1)) m - min (bd a) m = 0 := by omega
        rw [this]; simp [errFrom]
      · exact ⟨hε, fun v => by
          rw [Matrix.zero_mulVec, Traces.vecNorm_zero]; exact mul_nonneg hε (Traces.vecNorm_nonneg v)⟩
      · exact fun p q => by rw [Matrix.zero_apply, norm_zero]; exact h.far.F_nn a p q

lemma PrefixRecords.full (h : Q.PrefixRecords N bd Qa ε_J F δ) : Q.TileRecords N bd Qa ε_J F δ :=
  ⟨h.bd_zero, h.bd_mono, h.bd_last, h.far, fun a ha => h.split a ha _ le_rfl⟩

/-- **All deletion pivots are invertible.** Induction over the prefixes: the cap at a prefix gives
the next pivot, which gives the elimination identity and hence the cap at the next prefix. -/
theorem pivots_of_prefix (hL : Q.Laws) {ρ δD Bc ρ₁ : ℝ} {M_ov : ℕ} (hρ : 1 / 2 < ρ) (hB : Ball (Q.K 0) ρ)
    (hsupp : ∀ k ≤ Q.n, SuppOn (Q.S k) (Q.K k)) (hrec : Q.PrefixRecords N bd Qa ε_J F δ)
    (hε : 0 ≤ ε_J) (hδD : 0 ≤ δD) (hBc : 0 ≤ Bc)
    (hD : ∀ k ≤ Q.n, ∀ i, ‖Q.cumFrom 0 k i - 1‖ ≤ δD)
    (hc : ∀ b j, b + j ≤ Q.n → ∀ i, ‖Q.cumFrom b j i‖ ≤ Bc)
    (hov : ∀ p, ((Finset.range N).filter fun a => p ∈ Qa a).card ≤ M_ov)
    (hρ₁ : ρ + δD * (2 + δD) * (2 * ρ + 1) / 2 +
      Bc ^ 2 * (M_ov * ε_J + δ) / 2 ≤ ρ₁) (hρ₁1 : ρ₁ < 1) :
    ∀ k < Q.n, IsUnit (1 - pivotBlock (Q.S k \ Q.S (k + 1)) (Q.K k)).det := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hLt : (Q.trunc k).Laws :=
      { start := hL.start
        anti := fun j hj => hL.anti j (lt_trans hj hk)
        c_ne := fun j hj => hL.c_ne j (lt_trans hj hk)
        c_off := fun j hj => hL.c_off j (lt_trans hj hk)
        c_del := fun j hj => hL.c_del j (lt_trans hj hk) }
    have hS : SchurRel (Q.S k) ((Q.trunc k).tot k) (Q.K k) :=
      (Q.trunc k).schurRel_prefix hLt (fun j hj => ih j hj (lt_trans hj hk)) k le_rfl
    have hE : Traces.OpNormLe ((Q.trunc k).errFrom 0 k)
        (Bc ^ 2 * (M_ov * ε_J + δ)) :=
      (Q.trunc k).errFrom_norm_le (hrec.trunc hε hk.le) hε hBc
        (fun b hb i => by
          rw [trunc_cumFrom]; exact hc b (k - b) (by have : b ≤ k := hb; omega) i) hov
    have hB1 : Ball ((Q.trunc k).tot k) ρ₁ := by
      have h1 : Ball (Matrix.diagonal (Q.cumFrom 0 k) * Q.K 0 * Matrix.diagonal (Q.cumFrom 0 k))
          (ρ + δD * (2 + δD) * (2 * ρ + 1) / 2) := ball_congr_diag hδD hB (hD k hk.le)
      have h2 := Traces.opNormLe_add h1 (Traces.opNormLe_smul ((1 : ℂ) / 2) hE)
      have e : ((1 : ℂ) / 2) • (1 + (Q.trunc k).tot k) =
          ((1 : ℂ) / 2) • (1 + Matrix.diagonal (Q.cumFrom 0 k) * Q.K 0 * Matrix.diagonal (Q.cumFrom 0 k)) +
            ((1 : ℂ) / 2) • (Q.trunc k).errFrom 0 k := by
        rw [← smul_add, add_assoc]; unfold tot; rw [trunc_cumFrom]; rfl
      unfold Ball; rw [e]
      refine Traces.opNormLe_mono h2 (le_trans (le_of_eq ?_) hρ₁)
      norm_num; ring
    have hρ₁h : 1 / 2 ≤ ρ₁ := by
      have h1 : 0 ≤ δD * (2 + δD) * (2 * ρ + 1) / 2 := by positivity
      have h2 := hE.1
      linarith
    exact pivot_isUnit hρ₁1 (hS.ball hρ₁h hρ₁1.le hB1 (hsupp k hk.le)) _

end PhaseSeq

end Abstract

variable {L : ℕ} [NeZero L] {A₀ : Finset (Torus3D L)}

/-! ### Conversion factors -/

/-- Conversions of a sweep: a step without loss of ports changes the normalization of a two-port
site only by converting it from coupled to auxiliary, with relative change at most `η`; an auxiliary
site is never coupled again. -/
structure ConvData (A₀ : Finset (Torus3D L)) (n : ℕ) (M : ℕ → MassState L) (η : ℝ) : Prop where
  factor : ∀ k < n, portAlive A₀ (M (k + 1)) = portAlive A₀ (M k) → ∀ i ∈ (M k).act, (M k).mass i = 1 →
    (M (k + 1)).A i = (M k).A i ∨ (((M k).site i).kind = .coupled ∧ ((M (k + 1)).site i).kind ≠ .coupled ∧
      ‖(M (k + 1)).A i / (M k).A i - 1‖ ≤ η)
  stays : ∀ k < n, ∀ i, ((M k).site i).kind ≠ .coupled → ((M (k + 1)).site i).kind ≠ .coupled

variable {n : ℕ} {Ms : ℕ → MassState L} {w q η : ℝ}

/-- A site is converted at most once, so every product of conversion factors is within `η` of `1`. -/
lemma cum_close (hC : ConvData A₀ n Ms η) (hη : 0 ≤ η) (hA : ∀ k ≤ n, ∀ i ∈ (Ms k).act, (Ms k).A i ≠ 0)
    (b : ℕ) (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) : ∀ j, b + j ≤ n →
      ‖(portPhase A₀ w q n Ms).cumFrom b j p - 1‖ ≤ η ∧
        ((portPhase A₀ w q n Ms).cumFrom b j p ≠ 1 → ((Ms (b + j)).site (portSiteOf p)).kind ≠ .coupled) := by
  intro j
  induction j with
  | zero => intro _; simp [PhaseSeq.cumFrom, hη]
  | succ j ih =>
    intro hj
    have hk : b + j < n := by omega
    obtain ⟨h1, h2⟩ := ih hk.le
    have e : (portPhase A₀ w q n Ms).cumFrom b (j + 1) p =
        portC A₀ (Ms (b + j)) (Ms (b + j + 1)) p * (portPhase A₀ w q n Ms).cumFrom b j p := rfl
    have hcase : portC A₀ (Ms (b + j)) (Ms (b + j + 1)) p = 1 ∨
        (((Ms (b + j)).site (portSiteOf p)).kind = .coupled ∧
          ((Ms (b + j + 1)).site (portSiteOf p)).kind ≠ .coupled ∧
            ‖portC A₀ (Ms (b + j)) (Ms (b + j + 1)) p - 1‖ ≤ η) := by
      unfold portC
      split_ifs with hc
      · rcases hC.factor (b + j) hk hc.1 _ hc.2.1 hc.2.2 with h3 | h3
        · left; rw [h3, div_self (hA _ hk.le _ hc.2.1)]
        · right; exact h3
      · left; rfl
    rw [e, ← add_assoc]
    rcases hcase with h3 | ⟨h3, h4, h5⟩
    · rw [h3, one_mul]
      exact ⟨h1, fun h => hC.stays (b + j) hk _ (h2 h)⟩
    · have h6 : (portPhase A₀ w q n Ms).cumFrom b j p = 1 := by
        by_contra hne; exact h2 hne h3
      rw [h6, mul_one]; exact ⟨h5, fun _ => h4⟩

lemma cum_ports (b j : ℕ) (i : {i // i ∈ A₀}) : (portPhase A₀ w q n Ms).cumFrom b j (.inl i) =
    (portPhase A₀ w q n Ms).cumFrom b j (.inr i) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [PhaseSeq.cumFrom, ih]; rfl

/-! ### O2: the cap -/

/-- Entering and post-sweep state of a sweep run with weights `w + q = 1`. -/
structure SweepEnds (P : ScaleParams) (st_in st_sw : GlobalStageState L) (n : ℕ)
    (M : ℕ → MassState L) : Prop where
  path : MassPath st_in.activeSet n M
  entry : (M 0).Matches st_in
  exit : (M n).Matches st_sw
  t_in : st_in.t = (M 0).t
  t_sw : st_sw.t = P.q * (M n).t
  mass_out : ∀ i ∈ st_sw.activeSet, (M n).mass i ≠ 1

variable {P : ScaleParams} {st_in st_sw : GlobalStageState L}

lemma SweepEnds.sub (h : SweepEnds P st_in st_sw n Ms) : st_sw.activeSet ⊆ st_in.activeSet := by
  have hanti : ∀ k ≤ n, (Ms k).act ⊆ (Ms 0).act := by
    intro k
    induction k with
    | zero => intro _; exact subset_rfl
    | succ k ih => intro hk; exact (h.path.act_anti k hk).trans (ih (Nat.le_of_succ_le hk))
  rw [← h.exit.act_eq, ← h.entry.act_eq]; exact hanti n le_rfl

/-- **O2 on the real sweep: shifted cap of the post-sweep state with fixed room.** -/
theorem hB_pre_of_sweep (hw2 : P.w ≤ 1 / 2) (h : SweepEnds P st_in st_sw n Ms)
    (hA : ∀ k ≤ n, ∀ i ∈ (Ms k).act, (Ms k).A i ≠ 0) (hη : 0 ≤ η)
    (hC : ConvData st_in.activeSet n Ms η) {ρ ε_J : ℝ} (hsym : st_in.activeKᵀ = st_in.activeK)
    (hρ : 1 / 2 < ρ) (hρ1 : ρ < 1) (hB : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st_in.activeK)) ρ)
    {N M_ov : ℕ} {bd : ℕ → ℕ}
    {Qa : ℕ → Finset ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet})} {F : ℕ → ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet}) → ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet}) → ℝ} {δ : ℝ}
    (hrec : (portPhase st_in.activeSet P.w P.q n Ms).PrefixRecords N bd Qa ε_J F δ)
    (hεJ : 0 ≤ ε_J)
    (hov : ∀ p, ((Finset.range N).filter fun a => p ∈ Qa a).card ≤ M_ov)
    (hsmall : η * (2 + η) * (2 * ρ + 1) +
      2 * ((1 + η) ^ 2 * (M_ov * ε_J + δ)) / (1 - ρ) ^ 2 ≤ capGain P.w ρ) :
    Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st_sw.activeK)) (ρ - capGain P.w ρ) := by
  set Q := portPhase st_in.activeSet P.w P.q n Ms with hQ
  have hw := P.hw_pos
  have hq := P.hq0
  have hm0 : ∀ i ∈ st_in.activeSet, (Ms 0).mass i = 1 := fun i hi => (h.path.start i hi).2
  have hL : Q.Laws := portPhase_laws P.w P.q h.path hA
  have h0 : Q.K 0 = Replay.dupMat P.w P.q st_in.activeK := portK_entry hw.le hq.le h.entry hm0 h.t_in
  let φ : {i // i ∈ st_sw.activeSet} → {i // i ∈ st_in.activeSet} := fun b => ⟨b.1, h.sub b.2⟩
  have hφ : Function.Injective φ := fun a b hab =>
    Subtype.ext (congrArg (fun x : {i // i ∈ st_in.activeSet} => x.1) hab)
  have hSn : Q.S Q.n = resImg φ := by
    ext p
    refine (portAlive_exit h.exit h.sub h.mass_out p).trans ?_
    unfold resImg
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩
  have hcum : ∀ b j, b + j ≤ Q.n → ∀ p, ‖Q.cumFrom b j p - 1‖ ≤ η := fun b j hj p =>
    (cum_close hC hη hA b p j hj).1
  have hcumB : ∀ b j, b + j ≤ Q.n → ∀ p, ‖Q.cumFrom b j p‖ ≤ 1 + η := fun b j hj p => by
    have h1 := norm_add_le (Q.cumFrom b j p - 1) 1
    rw [sub_add_cancel, norm_one] at h1; linarith [hcum b j hj p]
  have hBdup : Ball (Q.K 0) ρ := by
    rw [h0]; exact dupMat_shifted_cap hw.le hq.le P.hwq hρ.le _ hB
  have hpiv : ∀ k < Q.n, IsUnit (1 - pivotBlock (Q.S k \ Q.S (k + 1)) (Q.K k)).det := by
    set ε := (1 + η) ^ 2 * (M_ov * ε_J + δ) with hε
    have hε0 : 0 ≤ ε := mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hεJ)
      hrec.far.nn)
    have hle := capGain_le (ρ := ρ) hw hw2 hρ1
    have h2 : 2 * ε ≤ 2 * ε / (1 - ρ) ^ 2 := by
      rw [le_div_iff₀ (by have : 0 < 1 - ρ := by linarith
                          positivity)]
      have : (1 - ρ) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    refine PhaseSeq.pivots_of_prefix (ρ₁ := (1 + ρ) / 2) hL hρ hBdup
      (fun k _ => portK_supp P.w P.q) hrec hεJ hη (by linarith : (0 : ℝ) ≤ 1 + η)
      (fun k hk p => hcum 0 k (by rw [zero_add]; exact hk) p) hcumB hov ?_ (by linarith)
    have : 0 ≤ η * (2 + η) * (2 * ρ + 1) := by positivity
    linarith
  have hmain := sweep_end_cap hφ hw hw2 P.hwq Q hL hsym hρ hρ1 hB h0 hSn
    (hSn ▸ portK_supp P.w P.q) hpiv (fun i => cum_ports 0 Q.n i) hη
    (fun i => hcum 0 Q.n (by rw [zero_add]) _) hrec.full hεJ (by linarith : (0 : ℝ) ≤ 1 + η)
    (fun k hk p => hcumB k (Q.n - k) (by omega) p) hov hsmall
  have hfin : (Q.K Q.n).submatrix (fun b => Sum.inr (φ b)) (fun b => Sum.inr (φ b)) = st_sw.activeK := by
    ext i j; exact portK_exit hq.le h.exit h.sub h.mass_out h.t_sw i j
  rw [hfin] at hmain; exact hmain

/-! ### O1: the two-port comparison -/

/-- **O1 on the real sweep: `hX_rel`** in the shape of `GapALegal.broad_sharp_pre_of_endpoint`. -/
theorem hX_rel_of_mass (hwq' : P.w ≤ P.q) (h : SweepEnds P st_in st_sw n Ms)
    (hne : st_in.activeSet.Nonempty) (hb : 0 < st_in.t0 * st_in.t)
    (hpn : ∀ k ≤ n, ∀ i ∈ (Ms k).act, 0 ≤ massP (Ms k) i) {m₀ c_b C_b : ℝ} (hm : 0 < m₀)
    (hcb : 0 < c_b) (hCb : 0 < C_b) (hp : ∀ i ∈ st_in.activeSet, 0 < st_in.siteP i)
    (hFsym : ∀ i j, st_in.activeF i j = st_in.activeF j i)
    (hM : ∀ i : {i // i ∈ st_in.activeSet},
      m₀ ≤ st_in.siteP i.1 * ∑ j, st_in.activeF i j * st_in.siteP j.1)
    (hbroad_in : ∀ z : {i // i ∈ st_in.activeSet} → ℂ, (∑ i, z i = 0) →
      c_b * (Traces.vecNormSq z + st_in.t0 * st_in.t * torusInvLap L (st_in.zeroPadActive z)) ≤
          st_in.activeInvForm z ∧
        st_in.activeInvForm z ≤
          C_b * (Traces.vecNormSq z + st_in.t0 * st_in.t * torusInvLap L (st_in.zeroPadActive z)))
    {N M_ov : ℕ} {bd : ℕ → ℕ}
    {Qa : ℕ → Finset ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet})}
    {Ra : ℕ → Finset (Torus3D L)} {Fa : ℕ → (({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet}) → ℂ) → (Torus3D L → ℂ) → ℝ}
    {δ ε_a ε_L : ℝ} (hεa : 0 ≤ ε_a) (hδ : 0 ≤ δ)
    (hT : (portEnergy st_in.activeSet P.w P.q n Ms).TileForms portSiteOf (st_in.t0 * st_in.t) N bd Qa Ra ε_a Fa δ)
    (hovQ : ∀ p, ((Finset.range N).filter fun a => p ∈ Qa a).card ≤ M_ov)
    (hovR : ∀ x, ((Finset.range N).filter fun a => x ∈ Ra a).card ≤ M_ov)
    (hε : (M_ov * ε_a + δ) * (4 * C_b + 2 / (P.w * m₀)) ≤ ε_L) (hε1 : ε_L < 1) :
    ∀ z : {i // i ∈ st_sw.activeSet} → ℂ, (∑ i, z i = 0) →
      let zA : {i // i ∈ st_in.activeSet} → ℂ := fun i => if hi : i.1 ∈ st_sw.activeSet then z ⟨i.1, hi⟩ else 0
      (1 + ε_L)⁻¹ * (P.q * SweepCommit.dualForm (twoPortDirichlet P.w P.q (fun i => st_in.siteP i.1) st_in.activeF) (Sum.elim 0 zA)) ≤
          st_sw.activeInvForm z ∧
        st_sw.activeInvForm z ≤
          (1 - ε_L)⁻¹ * (P.q * SweepCommit.dualForm (twoPortDirichlet P.w P.q (fun i => st_in.siteP i.1) st_in.activeF) (Sum.elim 0 zA)) :=
  hX_rel_of_sweep P st_in st_sw h.sub hne hwq' hb hm hcb hCb hp hFsym hM hbroad_in
    (portEnergy st_in.activeSet P.w P.q n Ms) (portEnergy_laws P.w P.q h.path hpn)
    (portForm_entry P.hw_pos.le P.hq0.le h.entry (fun i hi => (h.path.start i hi).2) h.t_in)
    (fun p => portAlive_exit h.exit h.sub h.mass_out p)
    (fun f => portForm_exit P.hq0.le h.exit h.sub h.mass_out h.t_sw f) hεa hδ hT hovQ hovR hε hε1

end

end Anderson3D.GapALegalForm
