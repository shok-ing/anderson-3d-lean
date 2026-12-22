import Anderson3D.AugSweepWhole

/-!
# The augmented sweep, part 16: the pivots of a sweep

The hypotheses of the extension of the test, verified for a committed sweep.

* `AccInv`: at every tile boundary a surviving site has mass `1` or `q`; if the mass is `1`, its data are those before the
  sweep, up to the pending mark. `accInv_step` keeps it through one committed trial.
* `FreshS`: inside a trial an unvisited site has its data from before the sweep, possibly converted. A conversion keeps
  `Im r` (`preconvertSite_im`) and replaces `A` by the modulus of its stored version.
* `PivQ`: what is needed at a pivot `x`: its weight is `w A κ(A)`; the row of `x` in the bits is contracted by the weight
  `Im r`; the rest of the row is bounded.
* `slot_facts`: every slot of every committed trial has these properties, from `PreCaps` alone, in all regimes.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapALegal
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

/-! ## Unvisited sites -/

/-- `cur` is `e`, possibly converted at the clock `t`, up to the pending mark. -/
def FreshS (t : ℝ) (e cur : SiteData) : Prop := ∃ p, cur = withP e p ∨ cur = withP (preconvertSite t e) p

lemma preconvertSite_withP (t : ℝ) (e : SiteData) (p : Bool) :
    preconvertSite t (withP e p) = withP (preconvertSite t e) p := by
  unfold preconvertSite withP
  dsimp only
  split_ifs <;> rfl

lemma preconvertSite_im {t : ℝ} (ht : t ≠ 0) (e : SiteData) : (preconvertSite t e).rExact.im = e.rExact.im := by
  unfold preconvertSite
  split_ifs
  · dsimp only
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_im, Complex.im_ofReal_mul]
    field_simp
    ring
  · rfl

/-- The normalization `A` of the data `e` at the clock `t`. -/
def datA (t : ℝ) (e : SiteData) : ℂ := if e.kind = .coupled then Replay.A_coupled e.a t e.rExact else (e.ℓ : ℂ)

lemma FreshS.im {t : ℝ} (ht : t ≠ 0) {e cur : SiteData} (h : FreshS t e cur) : cur.rExact.im = e.rExact.im := by
  obtain ⟨p, rfl | rfl⟩ := h
  · rfl
  · exact preconvertSite_im ht e

/-- The error of the stored modulus. -/
def ConvErr (t ε : ℝ) (e : SiteData) : Prop :=
  e.kind = .coupled → |‖Replay.A_coupled e.a t e.rStored‖ - ‖Replay.A_coupled e.a t e.rExact‖| ≤ ε

/-- The normalization of an unvisited site: the one before the sweep, or a nonnegative number close to its modulus. -/
lemma FreshS.datA {t ε : ℝ} {e cur : SiteData} (h : FreshS t e cur) (he : ConvErr t ε e) :
    datA t cur = datA t e ∨ (datA t cur = (‖datA t cur‖ : ℂ) ∧ |‖datA t cur‖ - ‖datA t e‖| ≤ ε) := by
  obtain ⟨p, rfl | rfl⟩ := h
  · exact Or.inl rfl
  · by_cases hk : e.kind = .coupled
    · right
      have h1 : AugSweep.datA t (withP (preconvertSite t e) p) = ((‖Replay.A_coupled e.a t e.rStored‖ : ℝ) : ℂ) := by
        unfold AugSweep.datA preconvertSite withP
        simp [hk]
      have h2 : AugSweep.datA t e = Replay.A_coupled e.a t e.rExact := ite_eq_left hk
      rw [h1, h2, Complex.norm_real, norm_norm]
      exact ⟨rfl, he hk⟩
    · left
      unfold AugSweep.datA preconvertSite withP
      simp [hk]

section Sweep

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ} {Ω : Type} {sch : SweepSchedule P H Ω s}

/-- **The state at a tile boundary**, against the state `st0` before the sweep. -/
structure AccInv (st0 : GlobalStageState H.L) (acc : SweepAccM H.L sch.nT) : Prop where
  act : acc.st.activeSet ⊆ st0.activeSet
  mass : ∀ x ∈ acc.st.activeSet, acc.mass x = 1 ∨ acc.mass x = P.q
  fresh : ∀ x ∈ acc.st.activeSet, acc.mass x = 1 → ∃ p, acc.st.site x = withP (st0.site x) p

lemma accInv_init (st0 : GlobalStageState H.L) : AccInv st0 (SweepAccM.init sch.nT st0) :=
  ⟨Finset.Subset.refl _, fun _ _ => Or.inl rfl, fun x _ _ => ⟨(st0.site x).pending, rfl⟩⟩

variable {st0 : GlobalStageState H.L} {acc acc' : SweepAccM H.L sch.nT} {l : ℕ} {T : TileConfig P H s l}
  {st1 : GlobalStageState H.L} {σ₁ : Torus3D H.L → Bool} {ω₁ : TileOmega P H T} {r : ℕ → TileExecState P H T}

lemma CommTrial.act_sub (h : CommTrial sch acc acc' T st1 σ₁ ω₁ r) (n : ℕ) :
    (r n).curSt.activeSet ⊆ acc.st.activeSet := by
  have h1 := (tracked_runTileFreeM T st1 acc.mass σ₁ sch.A_pass n ω₁).act
  have h2 : (initTileExecStateM T st1 acc.mass σ₁).curSt.activeSet = st1.activeSet := preconvertStateM_activeSet _ _ _ _
  rw [h2, h.act] at h1
  rw [h.run]; exact h1

/-- An unvisited site inside a trial. -/
theorem CommTrial.fresh (h : CommTrial sch acc acc' T st1 σ₁ ω₁ r) (hI : AccInv st0 acc) (hq : P.q ≠ 1)
    (hal : (r T.numSlots).spatialAlarm = false) {n : ℕ} (hn : n ≤ T.numSlots) {x : Torus3D H.L}
    (hx : x ∈ (r n).curSt.activeSet) :
    ((r n).portMass x = 1 ∨ (r n).portMass x = P.q) ∧
      ((r n).portMass x = 1 → FreshS (H.clock s) (st0.site x) ((r n).curSt.site x)) := by
  have hxa := h.act_sub n hx
  have hx1 : x ∈ st1.activeSet := h.act ▸ hxa
  have hal' : ∀ j ≤ T.numSlots, (runTileFreeM T st1 acc.mass σ₁ sch.A_pass j ω₁).spatialAlarm = false := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => rw [h.run] at hal; exact hal
    | of_succ k _ ih => exact runTileFreeM_noAlarm_prev T st1 acc.mass σ₁ sch.A_pass ω₁ k ih
  have hS := (runTileFreeM_inv T st1 acc.mass σ₁ sch.A_pass ω₁ n hn (hal' n hn)).1.site x
  have hkx := mem_act.1 hx
  rw [h.run] at hkx ⊢
  dsimp only at hkx ⊢
  have hm0 : preMass st1 acc.mass x = acc.mass x := ite_eq_left hx1
  generalize (runTileFreeM T st1 acc.mass σ₁ sch.A_pass n ω₁).curSt.site x = cur at *
  generalize (runTileFreeM T st1 acc.mass σ₁ sch.A_pass n ω₁).portMass x = pm at *
  cases hS with
  | keep _ =>
    refine ⟨by rw [hm0]; exact hI.mass x hxa, fun h1 => ?_⟩
    rw [hm0] at h1
    obtain ⟨p, hp⟩ := hI.fresh x hxa h1
    obtain ⟨p', hp'⟩ := h.site x
    rw [hp] at hp'
    unfold preSiteM
    rw [hp', h1, one_mul]
    split_ifs
    · refine ⟨p', Or.inr ?_⟩
      rw [preconvertSite_withP, preconvertSite_withP]; rfl
    · exact ⟨p', Or.inl rfl⟩
  | coup _ _ _ _ => exact ⟨Or.inr rfl, fun h => absurd h hq⟩
  | aux _ _ _ _ => exact ⟨Or.inr rfl, fun h => absurd h hq⟩
  | term _ _ _ _ _ _ _ h1 _ _ => exact absurd h1 hkx

/-- **One committed trial keeps the invariant.** -/
theorem accInv_step (h : CommTrial sch acc acc' T st1 σ₁ ω₁ r) (hI : AccInv st0 acc) (hq : P.q ≠ 1)
    (hal : (r T.numSlots).spatialAlarm = false) : AccInv st0 acc' := by
  have ha : acc'.st.activeSet = (r T.numSlots).curSt.activeSet := by
    ext x; rw [mem_act, mem_act, h.end_site]
  refine ⟨ha ▸ (h.act_sub _).trans hI.act, fun x hx => ?_, fun x hx h1 => ?_⟩
  · rw [ha] at hx; rw [h.end_mass]; exact (h.fresh hI hq hal le_rfl hx).1
  · rw [ha] at hx
    rw [h.end_mass] at h1
    rw [h.end_site]
    have hxa := h.act_sub _ hx
    have hx1 : x ∈ st1.activeSet := h.act ▸ hxa
    have hkx := mem_act.1 hx
    have hS := (runTileFreeM_end T st1 acc.mass σ₁ sch.A_pass ω₁ (by rw [h.run] at hal; exact hal)).site x
    rw [h.run] at hkx h1 ⊢
    dsimp only at hkx h1 ⊢
    have hm0 : preMass st1 acc.mass x = acc.mass x := ite_eq_left hx1
    generalize (runTileFreeM T st1 acc.mass σ₁ sch.A_pass T.numSlots ω₁).curSt.site x = cur at *
    generalize (runTileFreeM T st1 acc.mass σ₁ sch.A_pass T.numSlots ω₁).portMass x = pm at *
    cases hS with
    | keep hs =>
      rw [hm0] at h1
      obtain ⟨p, hp⟩ := hI.fresh x hxa h1
      obtain ⟨p', hp'⟩ := h.site x
      rw [hp] at hp'
      have hnot : x ∉ T.preconvSet st1 := fun hc => by
        have h2 : x ∈ T.Q_tile := by
          unfold TileConfig.preconvSet at hc
          split_ifs at hc <;> exact (Finset.mem_inter.1 hc).1
        rcases hs (List.mem_toFinset.1 h2) with h3 | h3
        · exact absurd h3 List.not_mem_nil
        · exact hkx h3
      unfold preSiteM
      rw [ite_eq_right hnot, hp']
      exact ⟨p', rfl⟩
    | coup _ _ _ _ => exact absurd h1 hq
    | aux _ _ _ _ => exact absurd h1 hq
    | term _ _ _ _ _ _ _ h2 _ _ => exact absurd h2 hkx

end Sweep

/-! ## The facts at one pivot -/

section Pivot

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [Fintype Ω]

/-- **What the elimination needs at a pivot.** `α` the normalizations before the sweep, `dd` the weight `Im r` before the
sweep, `D₀` the active sites before the sweep, `w` the bit mass. -/
def PivQ (κ : ℂ →+* ℂ) (bit : Ω → ι) (D₀ : Finset Ω) (α : Ω → ℂ) (dd : Ω → ℝ) (dι : ι → ℝ) (w ε ρ Kr : ℝ) (a : Node ι)
    (p : Option ι) (θ : ℂ) (_S' : Finset ι) : Prop :=
  ∀ i, p = some i → ∃ x ∈ D₀, i = bit x ∧
    (∃ A : ℂ, θ = (w : ℂ) * (A * κ A) ∧ (A = α x ∨ (A = (‖A‖ : ℂ) ∧ |‖A‖ - ‖α x‖| ≤ ε))) ∧
    ‖θ * a.M i i‖ < 1 ∧
    ‖θ‖ * ∑ j ∈ a.S ∩ Finset.univ.image bit, ‖a.M i j‖ * dι j ≤ ρ * dd x ∧
    ‖θ‖ * ∑ j ∈ a.S \ Finset.univ.image bit, ‖a.M i j‖ ≤ Kr * dd x

/-- A bit which is lost without being the pivot is lost together with its reserve. -/
def LostQ (bit res : Ω → ι) (a : Node ι) (p : Option ι) (S' : Finset ι) : Prop :=
  ∀ x, bit x ∈ a.S → bit x ∉ S' → p = some (bit x) ∨ res x ∉ S'

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T} {C : ℝ}

/-- **The lag in the form used by the contraction**: `|A|² Im G_xx ≤ (1 + t C²) Im r + C² t^a*` at mass one. -/
theorem PreCaps.im_diag (h : PreCaps T C st) (hC : 0 < C) {x : Torus3D H.L} (hx : x ∈ st.curSt.activeSet)
    (hm : st.portMass x = 1) : ‖tileSiteA T st x‖ ^ 2 * (st.fullG x x).im ≤
      (1 + T.t * C ^ 2) * (st.curSt.site x).rExact.im + C ^ 2 * T.t ^ Freedman.aStarPar := by
  have hA0 : tileSiteA T st x ≠ 0 := fun h0 => by
    have := h.A_lo x hx; rw [h0, norm_zero] at this; exact absurd this (not_le.2 (inv_pos.2 hC))
  have hAhi := h.A_hi x hx
  have hU := h.lag x hx
  have hr0 : 0 < (st.curSt.site x).rExact.im := (inv_pos.2 hC).trans_le (h.r_im x hx)
  have hrn := h.r_norm x hx
  have ht0 := T.t_pos
  have hprod : ‖tileSiteA T st x‖ * ‖tileDiagU T st x‖ ≤ C ^ 2 * T.t ^ Freedman.aStarPar := by
    refine (mul_le_mul hAhi hU (norm_nonneg _) hC.le).trans (le_of_eq (by ring))
  set A := tileSiteA T st x with hAd
  by_cases hk : (st.curSt.site x).kind = .coupled
  · have hAe : A = Replay.A_coupled (st.curSt.site x).a T.t (st.curSt.site x).rExact := by
      rw [hAd]; unfold tileSiteA; rw [ite_eq_left hk, hm, one_mul]
    have hUe : tileDiagU T st x = A * st.fullG x x - (st.curSt.site x).rExact := by
      unfold tileDiagU Replay.U_coupled; rw [ite_eq_left hk, hm, one_mul, hAe]
    set U := tileDiagU T st x
    set r := (st.curSt.site x).rExact
    have hG : st.fullG x x = r / A + U / A := by rw [hUe]; field_simp; ring
    have him : (r / A).im = (1 + T.t * ‖r‖ ^ 2) * r.im / ‖A‖ ^ 2 := by rw [hAe]; exact Replay.im_div_A_coupled _ _ _
    have hAn : 0 < ‖A‖ := norm_pos_iff.2 hA0
    have h1 : (U / A).im ≤ ‖U‖ / ‖A‖ := (Complex.im_le_norm _).trans_eq (norm_div _ _)
    rw [hG, Complex.add_im, him, mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_div_cancel₀ _ (pow_ne_zero 2 hAn.ne')]
      refine mul_le_mul_of_nonneg_right ?_ hr0.le
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hrn 2) ht0.le)
    · refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans (le_trans (le_of_eq ?_) hprod)
      field_simp
  · have hAe : A = ((st.curSt.site x).ℓ : ℂ) := by rw [hAd]; unfold tileSiteA; rw [ite_eq_right hk]
    have hUe : tileDiagU T st x = A * st.fullG x x - (st.curSt.site x).rExact / A := by
      unfold tileDiagU Replay.U_aux; rw [ite_eq_right hk, hAe]
    set U := tileDiagU T st x
    set r := (st.curSt.site x).rExact
    set e := (st.curSt.site x).ℓ
    have h2 : ((e ^ 2 : ℝ) : ℂ) * st.fullG x x = r + (e : ℂ) * U := by
      rw [hUe, hAe]
      have he : (e : ℂ) ≠ 0 := hAe ▸ hA0
      push_cast; field_simp; ring
    have h3 : e ^ 2 * (st.fullG x x).im = r.im + e * U.im := by
      have := congrArg Complex.im h2
      rwa [Complex.im_ofReal_mul, Complex.add_im, Complex.im_ofReal_mul] at this
    have hAn : ‖A‖ = |e| := by rw [hAe, Complex.norm_real, Real.norm_eq_abs]
    rw [hAn, sq_abs, h3]
    refine add_le_add ?_ ?_
    · nlinarith [mul_nonneg (mul_nonneg ht0.le (sq_nonneg C)) hr0.le]
    · rw [hAn] at hprod
      refine le_trans ?_ hprod
      calc e * U.im ≤ |e * U.im| := le_abs_self _
        _ = |e| * |U.im| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _)

omit [DecidableEq ι] [Fintype ι] in
lemma stack_bit {L : ℕ} [NeZero L] {U : Matrix ι (Torus3D L) ℂ} {bit : Torus3D L → ι}
    (hrow : ∀ x z, U (bit x) z = if z = x then 1 else 0) (R : Matrix (Torus3D L) (Torus3D L) ℂ) (x y : Torus3D L) :
    (U * R * Uᵀ) (bit x) (bit y) = R x y := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hrow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mul_apply]
  simp [hrow]

/-- The smallness of the clock used at the pivots. -/
structure PivSmall (C t : ℝ) : Prop where
  lag : t * C ^ 2 + C ^ 3 * t ^ Freedman.aStarPar ≤ 1 / 2
  one : t * C ^ 4 < 1

/-- **The facts at the pivot `x`**, at a state with `PreCaps`. `hfr`: the unvisited sites have the data from before the
sweep. -/
theorem pivQ_of_caps (hC : 1 ≤ C) (h : PreCaps T C st) (hs : PivSmall C T.t) {κ : ℂ →+* ℂ} (iso : ∀ z, ‖κ z‖ = ‖z‖)
    {U : Matrix ι (Torus3D H.L) ℂ} {b : ℝ} (hU : Stack U b) {bit : Torus3D H.L → ι}
    (hrow : ∀ x z, U (bit x) z = if z = x then 1 else 0) {st0 : GlobalStageState H.L} {ε : ℝ}
    (hact : st.curSt.activeSet ⊆ st0.activeSet)
    (hfr : ∀ y ∈ st.curSt.activeSet, st.portMass y = 1 → FreshS T.t (st0.site y) (st.curSt.site y))
    (hε : ∀ y ∈ st0.activeSet, ConvErr T.t ε (st0.site y)) {dd : Torus3D H.L → ℝ} {dι : ι → ℝ}
    (hdd : ∀ y ∈ st0.activeSet, dd y = (st0.site y).rExact.im) (hdι : ∀ y, dι (bit y) = dd y) {x : Torus3D H.L}
    (hx : x ∈ st.remSlots) (S' : Finset ι) :
    (x ∈ st.curSt.activeSet → 1 - pivA T κ st x * (rawH T st x x * κ (rawH T st x x)) ≠ 0) ∧
    PivQ κ bit st0.activeSet (fun y => datA T.t (st0.site y)) dd dι P.w ε (P.w * (3 / 2))
      (P.w * C ^ 3 * (b ^ 4 * (C ^ 2 / P.q))) (nodeT κ U bit st) (pivO bit st x) (pivA T κ st x) S' := by
  have hC0 : 0 < C := by linarith
  have ht0 := T.t_pos
  have hw0 : 0 ≤ P.w := by unfold ScaleParams.w; linarith [P.hq_lt1]
  have hw1 : P.w ≤ 1 := by unfold ScaleParams.w; linarith [P.hq0]
  have hbinj : Function.Injective bit := fun y y' e => by
    by_contra hne
    have h1 := hrow y y
    rw [e, hrow] at h1
    simp [hne] at h1
  have hKe : ∀ i j, ‖stackK κ U st i j‖ = ‖(U * rawH T st * Uᵀ) i j‖ ^ 2 := fun i j => by
    unfold stackK; rw [norm_mul, iso, sq]
  have hθn : pivA T κ st x = (P.w : ℂ) * (tileSiteA T st x * κ (tileSiteA T st x)) := rfl
  have hθe : ‖pivA T κ st x‖ = P.w * ‖tileSiteA T st x‖ ^ 2 := by
    rw [hθn, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0, norm_mul, iso, sq]
  have hent : x ∈ st.curSt.activeSet → ‖pivA T κ st x * (rawH T st x x * κ (rawH T st x x))‖ < 1 := fun hxa => by
    have h1 : ‖rawH T st x x‖ ^ 2 ≤ T.t * C ^ 2 := by
      unfold rawH
      rw [ite_eq_left ⟨hxa, hxa⟩, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0.le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h.entry x hxa x hxa) 2) ht0.le
    have h2 : ‖tileSiteA T st x‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h.A_hi x hxa) 2
    rw [norm_mul, norm_mul, iso, hθe, ← sq]
    calc _ ≤ 1 * C ^ 2 * (T.t * C ^ 2) := mul_le_mul (mul_le_mul hw1 h2 (sq_nonneg _) zero_le_one) h1 (sq_nonneg _)
          (by positivity)
      _ = T.t * C ^ 4 := by ring
      _ < 1 := hs.one
  refine ⟨fun hxa h0 => ?_, fun i hi => ?_⟩
  · have h1 := hent hxa
    rw [← sub_eq_zero.1 h0, norm_one] at h1
    exact lt_irrefl _ h1
  unfold pivO at hi
  split_ifs at hi with hxa
  cases hi
  have hm1 : st.portMass x = 1 := h.mass_rem x hx hxa
  have hx0 := hact hxa
  have hfx := hfr x hxa hm1
  have hddx : dd x = (st.curSt.site x).rExact.im := by rw [hdd x hx0, hfx.im ht0.ne']
  have hdx : C⁻¹ ≤ dd x := by rw [hddx]; exact h.r_im x hxa
  have hAe : tileSiteA T st x = datA T.t (st.curSt.site x) := by unfold tileSiteA datA; rw [hm1, one_mul]
  -- the row in the bits
  have hMle : ∀ i j, ‖(nodeT κ U bit st).M i j‖ ≤ ‖(U * rawH T st * Uᵀ) i j‖ ^ 2 := fun i j => by
    rw [← hKe]
    change ‖boxM _ _ i j‖ ≤ _
    unfold boxM
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hward : ∑ j ∈ (nodeT κ U bit st).S ∩ Finset.univ.image bit, ‖(nodeT κ U bit st).M (bit x) j‖ * dι j ≤
      (st.fullG x x).im := by
    have hinv := h.inv
    have hL : 3 ≤ H.L := by have := H.hL_ge8; omega
    have hu : IsUnit (ofExec T st).op.det := by
      rw [ofExec_op]; exact Matrix.isUnit_det_of_right_inverse hinv
    have hw := GapALegalForm.ward_row hL hu x
    rw [ofExec_res hinv] at hw
    have ha : (ofExec T st).act = st.curSt.activeSet := ofAcc_act _ _ _
    rw [hw, ha]
    have hsub : (nodeT κ U bit st).S ∩ Finset.univ.image bit ⊆ (st.curSt.activeSet.filter fun y => st.portMass y = 1).image bit := by
      intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hj
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h2
      obtain ⟨h3, h4⟩ := mem_liveT.1 h1
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨h3 y (by rw [hrow]; simp), h4 y rfl⟩)
    have hpos : ∀ y ∈ st.curSt.activeSet, 0 ≤ (ofExec T st).mass y * (ofExec T st).t * ((ofExec T st).site y).rExact.im *
        ‖st.fullG x y‖ ^ 2 := fun y hy => by
      have h1 : (ofExec T st).mass y = st.portMass y := ite_eq_left hy
      rw [h1]
      exact mul_nonneg (mul_nonneg (mul_nonneg (P.hq0.le.trans (h.mass y hy).1) ht0.le)
        ((inv_pos.2 hC0).le.trans (h.r_im y hy))) (sq_nonneg _)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_).trans ?_
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨hy1, -⟩ := Finset.mem_filter.1 hy
      refine mul_nonneg (norm_nonneg _) ?_
      rw [hdι, hdd y (hact hy1), ← (hfr y hy1 (Finset.mem_filter.1 hy).2).im ht0.ne']
      exact (inv_pos.2 hC0).le.trans (h.r_im y hy1)
    · rw [Finset.sum_image fun a _ b _ e => hbinj e]
      refine (Finset.sum_le_sum fun y hy => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y hy _ => hpos y hy)
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
      have hd : dι (bit y) = (st.curSt.site y).rExact.im := by
        rw [hdι, hdd y (hact hy1), ← (hfr y hy1 hy2).im ht0.ne']
      have hd0 : 0 ≤ (st.curSt.site y).rExact.im := (inv_pos.2 hC0).le.trans (h.r_im y hy1)
      have hmy : (ofExec T st).mass y = 1 := (ite_eq_left hy1 : (ofExec T st).mass y = st.portMass y).trans hy2
      rw [hd, hmy, one_mul]
      refine (mul_le_mul_of_nonneg_right (hMle _ _) hd0).trans (le_of_eq ?_)
      rw [stack_bit hrow]
      unfold rawH
      rw [ite_eq_left ⟨hxa, hy1⟩, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0.le]
      change _ = T.t * (st.curSt.site y).rExact.im * _
      ring
  have hrowx : ∑ j, ‖(U * rawH T st * Uᵀ) (bit x) j‖ ^ 2 ≤ b ^ 4 * (C ^ 2 / P.q) := h.stack_row hC0 hU (bit x)
  refine ⟨x, hx0, rfl, ⟨tileSiteA T st x, hθn, ?_⟩, ?_, ?_, ?_⟩
  · rw [hAe]; exact hfx.datA (hε x hx0)
  · have hMx : ‖(nodeT κ U bit st).M (bit x) (bit x)‖ ≤ ‖rawH T st x x * κ (rawH T st x x)‖ := by
      refine (hMle _ _).trans (le_of_eq ?_)
      rw [stack_bit hrow, norm_mul, iso, sq]
    refine lt_of_le_of_lt ?_ (hent hxa)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left hMx (norm_nonneg _)
  · have h1 := h.im_diag hC0 hxa hm1
    rw [← hddx] at h1
    have h2 : C ^ 2 * T.t ^ Freedman.aStarPar ≤ C ^ 3 * T.t ^ Freedman.aStarPar * dd x := by
      have h3 : 0 ≤ T.t ^ Freedman.aStarPar := Real.rpow_nonneg ht0.le _
      calc C ^ 2 * T.t ^ Freedman.aStarPar = C ^ 3 * T.t ^ Freedman.aStarPar * C⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hdx (by positivity)
    have hdx0 : 0 ≤ dd x := (inv_pos.2 hC0).le.trans hdx
    have h4 : ‖tileSiteA T st x‖ ^ 2 * (st.fullG x x).im ≤ 3 / 2 * dd x := by
      have := mul_le_mul_of_nonneg_right hs.lag hdx0
      nlinarith
    rw [hθe]
    calc _ ≤ P.w * ‖tileSiteA T st x‖ ^ 2 * (st.fullG x x).im :=
          mul_le_mul_of_nonneg_left hward (by positivity)
      _ = P.w * (‖tileSiteA T st x‖ ^ 2 * (st.fullG x x).im) := by ring
      _ ≤ P.w * (3 / 2 * dd x) := mul_le_mul_of_nonneg_left h4 hw0
      _ = _ := by ring
  · have h1 : ∑ j ∈ (nodeT κ U bit st).S \ Finset.univ.image bit, ‖(nodeT κ U bit st).M (bit x) j‖ ≤
        b ^ 4 * (C ^ 2 / P.q) :=
      ((Finset.sum_le_sum fun j _ => hMle _ _).trans (Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _)).trans hrowx
    have h2 : ‖tileSiteA T st x‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h.A_hi x hxa) 2
    have hR0 : 0 ≤ b ^ 4 * (C ^ 2 / P.q) := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hrowx
    rw [hθe]
    calc _ ≤ P.w * C ^ 2 * (b ^ 4 * (C ^ 2 / P.q)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hw0) h1 (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = P.w * C ^ 3 * (b ^ 4 * (C ^ 2 / P.q)) * C⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hdx (by positivity)

/-- A bit is lost only by its own slot or because its site is removed. -/
theorem lostQ_of_row {st' : TileExecState P H T} {x : Torus3D H.L} (h : StepRow st st' x) {κ : ℂ →+* ℂ}
    {U : Matrix ι (Torus3D H.L) ℂ} {bit res : Torus3D H.L → ι} (hrow : ∀ x z, U (bit x) z = if z = x then 1 else 0)
    (hres : ∀ x, U (res x) x ≠ 0) (hinj : Function.Injective bit) :
    LostQ bit res (nodeT κ U bit st) (pivO bit st x) (liveT U bit st') := by
  intro y hy hy'
  by_cases hya : y ∈ st'.curSt.activeSet
  · left
    obtain ⟨-, h2⟩ := mem_liveT.1 hy
    have h3 : ¬ ∀ z, bit y = bit z → st'.portMass z = 1 := fun hc => hy' (mem_liveT.2
      ⟨fun z hz => by rw [hrow] at hz; have : z = y := by simpa using hz
                      rw [this]; exact hya, hc⟩)
    push Not at h3
    obtain ⟨z, hz, hz1⟩ := h3
    have hzy := hinj hz
    subst hzy
    have hyx : y = x := by
      by_contra hne
      exact hz1 ((h.mass_ne y hya hne).trans (h2 y rfl))
    subst hyx
    exact ite_eq_left (h.act hya)
  · right
    exact fun hc => hya ((mem_liveT.1 hc).1 y (hres y))

end Pivot

end

end Anderson3D.AugSweep
